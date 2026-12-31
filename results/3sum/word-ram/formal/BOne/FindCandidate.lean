import BOne.FindRecord

/- Adapted from Word3/ResolveCandidate.lean in W1 for the B1 integer design. -/

/-! Complementary scans reject non-keys first, then test signed digit
    equations and read both original grouped weights on success. -/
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

open Accounting Collision

theorem guarded {f : X → Summary} {P : X → Prop} [DecidablePred P]
    {Q : {x // P x} → Prop} [DecidablePred Q]
    (hp : Tests C P) (hq : Tests (C.under P) Q)
    (hf : Quick (C.under P) (fun x => f x.1)) :
    Quick C (fun x => if h : P x then (if Q ⟨x,h⟩ then f x else blank) else blank) := by
  apply Quick.under (h:=hp)
  · apply Quick.under (h:=hq)
    · have e := (C.under P).enter Q
      apply Quick.change (f:=fun x => f x.1.1)
      · exact ⟨e.value hf.count,e.value hf.weight,e.value hf.test,fun k => e.value (hf.field k)⟩
      intro x
      rw [dite_eq_left x.1.2,ite_eq_left x.2]
    apply (Quick.blank _).change
    intro x
    rw [dite_eq_left x.1.2,ite_eq_right x.2]
  exact (Quick.blank _).change fun x => by rw [dite_eq_right x.2]

namespace Reads
variable (r : Reads C V) {a b : X → ℤ} {j : (x : X) → Fin (V x).inst.c}
include r

theorem candidate (z : Bool) (ha : Fast C a) (hb : Fast C b)
    (hj : NatFast C (fun x => (j x).val))
    (hp : Tests C (fun x => possible (V x).inst (V x).tags z (a x,b x) = true))
    (ok : ∀ x, possible (V x).inst (V x).tags z (a x,b x) = true →
      a x ∈ keys (V x).inst.A ∧ b x ∈ keys (V x).inst.B) :
    Quick C (fun x => contribution (V x).inst (V x).b (V x).off (V x).q
      (j x) (V x).tags z (a x,b x)) := by
  let P := fun x => possible (V x).inst (V x).tags z (a x,b x) = true
  let e := C.enter P
  have s := r.pull e
  have hc : Fast C (fun x => (V x).inst.C (j x)) := r.raw.colC C.self j hj
  have uv (y : {x // P x}) := ok y.val y.property
  have h := s.good_test (e.value ha) (e.value hb) (e.value hc)
    (fun y => in_range (x:=(V y.val).u) (Setup.firstA T w).col (uv y).1)
    (fun y => in_range (x:=(V y.val).u) (Setup.firstB T w).col (uv y).2)
    (fun y => (V y.val).u.ok.valuesC (j y.val))
  have g := s.read_record (e.value ha) (e.value hb) (fun y => (uv y).1) (fun y => (uv y).2)
  have z' := guarded (f:=fun x => record (V x).inst (a x,b x)) (P:=P) hp h g
  apply z'.change
  intro x
  by_cases hx : possible (V x).inst (V x).tags z (a x,b x) = true
  · simp only [P,hx,dite_eq_left,contribution,keep,Bool.true_and,decide_eq_true_eq]
  simp [P,hx,contribution,keep]

theorem candidateA (ha : Fast C a) (hj : NatFast C (fun x => (j x).val))
    (hk : ∀ x, a x ∈ keys (V x).inst.A) :
    Quick C (fun x => contribution (V x).inst (V x).b (V x).off (V x).q
      (j x) (V x).tags false (a x,(V x).inst.C (j x)-a x)) := by
  have hb := (r.raw.colC C.self j hj).sub ha
  apply r.candidate false ha hb (j:=j) hj
  · exact (r.keyB hb).change fun _ => by simp [possible]
  intro x h
  exact ⟨hk x,by simpa [possible] using h⟩

theorem candidateB (hb : Fast C b) (hj : NatFast C (fun x => (j x).val))
    (hk : ∀ x, b x ∈ keys (V x).inst.B) :
    Quick C (fun x => contribution (V x).inst (V x).b (V x).off (V x).q
      (j x) (V x).tags true ((V x).inst.C (j x)-b x,b x)) := by
  have ha := (r.raw.colC C.self j hj).sub hb
  apply r.candidate true ha hb (j:=j) hj
  · exact (r.singleA ha).change fun _ => by simp [possible]
  intro x h
  refine ⟨?_,hk x⟩
  exact (Labels.mem_singles.mp (by simpa [possible] using h :
    (V x).inst.C (j x) - b x ∈ Labels.singles (keys (V x).inst.A) (V x).tags.left)).1

end Reads
end BOne.Resolve
