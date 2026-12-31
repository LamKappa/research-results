import BOne.FindHistory
import BOne.FindMemory

/- Adapted from Word3/ResolveLedger.lean in W1 for the B1 integer design. -/

/-! Serial access to an entire family of carry records. The caller must
supply the physical words, not a function for answering target queries. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {U : X → BOne.Setup.Data T w} {R : X → ℕ}

def dest (u : BOne.Setup.Data T w) (R : ℕ) := past R u.inst.c (BOne.Dims.internal κ u.n)
def need (u : BOne.Setup.Data T w) (R : ℕ) := finalSize R u.inst.c (BOne.Dims.internal κ u.n)

structure Ledger (C : Context X) (U : X → BOne.Setup.Data T w) (R : X → ℕ) : Prop where
  source : Embeds C (Setup.source T w) U
  address : NatFast C R
  limit : ∀ {x D r}, C.ready x D r → dest (U x) (R x) ≤ D.words
  stored : ∀ {x D r}, C.ready x D r → History (U x) (R x) r

attribute [local irreducible] BOne.Size.Parameters.dimension BOne.Size.fixedBase
namespace Ledger
variable (a : Ledger C U R)
include a

theorem pull (e : Embeds E C π) : Ledger E (fun y => U (π y)) (fun y => R (π y)) :=
  ⟨a.source.chain e,e.nat a.address,fun h => a.limit (e.ready h),fun h => a.stored (e.ready h)⟩

theorem size (x : X) : C.n x = (U x).n := a.source.n x

theorem count : NatFast C (fun x => (U x).inst.c) :=
  a.source.nat (Setup.raw T w).target

theorem masks : NatFast C (fun x => carries κ (U x).n) :=
  NatFast.change (((Setup.raw T w).insideBOne.pull a.source).capacity 2) (fun _ => rfl)

theorem stop : NatFast C (fun x => dest (U x) (R x)) :=
  a.address.add (((NatFast.const C 4).mul a.count).mul a.masks)

theorem get {i : (x : X) → Fin (carries κ (U x).n)}
    {j : (x : X) → Fin (U x).inst.c}
    (hi : NatFast C (fun x => (i x).val)) (hj : NatFast C (fun x => (j x).val)) :
    Quick C (fun x => (entry (U x) (i x)).result (j x)) := by
  have hs : NatFast C (fun x => slot (R x) (U x).inst.c (i x).val) :=
    a.address.add (((NatFast.const C 4).mul a.count).mul hi)
  refine Quick.of_rows (N:=fun x => (U x).inst.c) (w:=w)
    (f:=fun x => (entry (U x) (i x)).result) (j:=j) hs hj ?_ ?_ ?_ ?_
  · intro x
    rw [a.size x]
    exact (entry (U x) (i x)).result_bound (j x)
  · intro x s
    rw [a.size x]
    exact ref_bound ((entry (U x) (i x)).sound (j x)) (U x).ok s
  · exact fun x => ((entry (U x) (i x)).sound (j x)).positive
  intro x D r h
  exact ⟨(fits_past (d:=BOne.Dims.internal κ (U x).n) (i x).isLt).trans (a.limit h),
    a.stored h (i x)⟩

theorem scan : RowScan C (fun x => carries κ (U x).n)
    (fun x => (U x).inst.c) (fun x => total (U x)) := by
  intro Y E π e j hj
  apply Scan.merge (t:=fun y i => (entry (U (π y)) i).result (j y)) (a.pull e).masks
  intro H F ρ u i hi
  exact ((a.pull e).pull u).get (i:=i) (j:=fun z => j (ρ z)) hi (u.nat hj)

end Ledger
end BOne.Resolve
