import BOne.FindChoose

/- Adapted from Word3/ResolveRow.lean in W1 for the B1 integer design. -/

/-! Each original target is processed in one carry using the two
    deletion scans, the decoded high rows and one low-label scan per
    witness field. The four scalar computations have a common rate. -/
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


namespace View
variable (v : View T w)

def price := v.droppedA.length + v.droppedB.length + (p^v.h+p^v.low)

theorem direct_ok (j : Fin v.inst.c) (z : Bool) :
    Sound v.inst j (direct v.inst v.b v.off v.q j v.tags z) := by
  have ok := BOne.Dims.size_ok T.cfg v.u.large v.u.ok
  exact direct_sound v.u.ok (Nat.zero_lt_of_lt ok.base) ok.big

theorem total (j : Fin v.inst.c) :
    (v.result j).total = Readback.tally v.inst v.b v.off (v.inst.C j) v.q
      (Accounting.pairsAll v.inst) := by
  have ok := BOne.Dims.size_ok T.cfg v.u.large v.u.ok
  exact part_total v.u.ok (Nat.zero_lt_of_lt ok.base) ok.big v.q j v.tags
    ((BOne.Seed.assembled_consistent T v.inst v.u.large v.u.ok j).projection v.q)

theorem result_bound (j : Fin v.inst.c) :
    (v.result j).total.1.natAbs ≤ (v.n+2)^degree w ∧
    (v.result j).total.2.natAbs ≤ (v.n+2)^degree w := by
  rw [v.total j]
  have one : (1:ℤ).natAbs ≤ (v.n+2)^w := Nat.one_le_pow _ _ (by omega)
  exact ⟨tally_bound (b:=v.b) (off:=v.off) (f:=fun _ => 1) (g:=fun _ => 1)
      v.u.ok (Finset.Subset.refl _) v.q _ (fun _ => one) (fun _ => one),
    tally_bound (b:=v.b) (off:=v.off) v.u.ok (Finset.Subset.refl _) v.q _
      v.u.ok.weightsA v.u.ok.weightsB⟩

end View

theorem ref_bound {x : Instance} {n : ℕ} {j : Fin x.c} {r : Summary}
    (h : Sound x j r) (hx : Admissible x n κ w) (z : Bool) :
    (ref r z).natAbs ≤ n := by
  unfold ref
  cases he : r.hit with
  | none => exact Nat.zero_le _
  | some p =>
    obtain ⟨i,k,_,h₁,h₂⟩ := h.witness p he
    have hi := i.isLt.trans_le hx.lengthA
    have hk := k.isLt.trans_le hx.lengthB
    cases z <;> simp [pick,takeRef,h₁,h₂] <;> omega

namespace Ready
variable (s : Ready C V)
include s

theorem scan {j : (x : X) → Fin (V x).inst.c} (hj : NatFast C (fun x => (j x).val)) :
    Scan C (fun x => (V x).price) (fun x => (V x).result (j x)) := by
  have ha := (s.scanA (j:=j) hj).widen (M:=fun x => (V x).price)
    (fun _ => by unfold View.price;omega)
  have hb := (s.scanB (j:=j) hj).widen (M:=fun x => (V x).price)
    (fun _ => by unfold View.price;omega)
  have hc := (s.live (j:=j) hj).widen (M:=fun x => (V x).price)
    (fun _ => Nat.le_add_left ..)
  exact ha.join (hb.join hc (fun x => ((V x).direct_ok (j x) true).positive))
    (fun x => ((V x).direct_ok (j x) false).positive)

end Ready
end BOne.Resolve
