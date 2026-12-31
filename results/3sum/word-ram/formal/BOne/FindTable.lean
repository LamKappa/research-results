import BOne.FindSearch

/- Adapted from Word3/ResolveTable.lean in W1 for the B1 integer design. -/

/-! Physical two-block output from Columns.read. A position uses its own
    two output rows, including when an earlier target has the same value. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {V : X → View T w}

open Accounting Readback

variable {x : Instance} {d n b off : ℕ}

def degree (w : ℕ) := 2 + ((w+1)+(w+1))

theorem tally_bound (hx : Admissible x n κ w) {s : Finset Pair} (hs : s ⊆ pairsAll x)
    (q : Carry.Pattern d) (c : ℤ)
    {f : Fin x.a → ℤ} {g : Fin x.b → ℤ}
    (hf : ∀ i, (f i).natAbs ≤ (n+2)^w) (hg : ∀ i, (g i).natAbs ≤ (n+2)^w) :
    (accepted b off c q s (pairWeight x f g)).natAbs ≤ (n+2)^degree w := by
  have ha := Zero.C5.grouped_bound (v:=x.A) hx.lengthA hf
  have hb := Zero.C5.grouped_bound (v:=x.B) hx.lengthB hg
  have hs' := Zero.C5.pair_bound hx hs
  apply (Zero.sum_bound (C:=(n+2)^(w+1) * (n+2)^(w+1)) ?_).trans
  · rw [degree,Nat.pow_add _ 2 _,Nat.pow_add _ (w+1) (w+1)]
    exact Nat.mul_le_mul_right _ hs'
  intro t _
  split
  · rw [pairWeight,Int.natAbs_mul]
    exact Nat.mul_le_mul (ha _) (hb _)
  exact Nat.zero_le _

namespace View
variable (v : View T w)

def values (j : Fin v.inst.c) (i : Fin (p^v.h)) :=
  tallies v.inst v.b v.off v.q j v.tags i

def addr (j : Fin v.inst.c) (i : Fin (p^v.h)) := j.val*p^v.h+i.val

theorem valid (j : Fin v.inst.c) (i : Fin (p^v.h)) : v.addr j i < v.size :=
  Kron.block_lt j.isLt i.isLt

theorem limits (j : Fin v.inst.c) (i : Fin (p^v.h)) :
    (v.values j i).1.natAbs ≤ (v.n+2)^degree w ∧
    (v.values j i).2.natAbs ≤ (v.n+2)^degree w := by
  have hs := Readback.sub v.inst v.tags (v.inst.C j) (some (some (label p v.h i)))
  have one : (1:ℤ).natAbs ≤ (v.n+2)^w := Nat.one_le_pow _ _ (by omega)
  exact ⟨tally_bound (b:=v.b) (off:=v.off) (f:=fun _ => 1) (g:=fun _ => 1)
      v.u.ok hs v.q _ (fun _ => one) (fun _ => one),
    tally_bound (b:=v.b) (off:=v.off) v.u.ok hs v.q _ v.u.ok.weightsA v.u.ok.weightsB⟩

theorem physical {r : Store} (h : v.available r) (j : Fin v.inst.c) (i : Fin (p^v.h)) :
    (r (v.out + v.addr j i),r (v.out+v.size + v.addr j i)) = v.values j i := by
  let E := label p v.h i
  have h₀ := (h.2.2 j E).1
  have ok := BOne.Dims.size_ok T.cfg v.u.large v.u.ok
  have h₁ := Readback.eval_eq (Nat.zero_lt_of_lt ok.base) ok.prime
    (BOne.Seed.assembled_consistent T v.inst v.u.large v.u.ok j) (v.q,some (some E))
  have he : Columns.cellID j E = v.addr j i := by
    simp only [Columns.cellID,E,label,Equiv.apply_symm_apply]
    rfl
  have h' := h₀.trans h₁
  erw [he] at h'
  exact h'

end View
namespace Reads
variable (r : Reads C V) {j : (x : X) → Fin (V x).inst.c}
    {i : (x : X) → Fin (p^(V x).h)}
include r

theorem addr (hj : NatFast C (fun x => (j x).val)) (hi : NatFast C (fun x => (i x).val)) :
    NatFast C (fun x => (V x).addr (j x) (i x)) :=
  (hj.mul (r.high.capacity p)).add hi

theorem count (hj : NatFast C (fun x => (j x).val)) (hi : NatFast C (fun x => (i x).val)) :
    Fast C (fun x => ((V x).values (j x) (i x)).1) := by
  apply Fast.load (r.out.add (r.addr (j:=j) (i:=i) hj hi))
  · intro x D m h
    have ha := (V x).valid (j x) (i x)
    have hb := r.area h
    exact ⟨by omega,congrArg Prod.fst ((V x).physical (r.ready h) _ _)⟩
  exact ⟨degree w,fun x => by rw [r.eq];exact ((V x).limits _ _).1⟩

theorem weight (hj : NatFast C (fun x => (j x).val)) (hi : NatFast C (fun x => (i x).val)) :
    Fast C (fun x => ((V x).values (j x) (i x)).2) := by
  apply Fast.load ((r.out.add r.size).add (r.addr (j:=j) (i:=i) hj hi))
  · intro x D m h
    have ha := (V x).valid (j x) (i x)
    have hb := r.area h
    exact ⟨by omega,congrArg Prod.snd ((V x).physical (r.ready h) _ _)⟩
  exact ⟨degree w,fun x => by rw [r.eq];exact ((V x).limits _ _).2⟩

end Reads
end BOne.Resolve
