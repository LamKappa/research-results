import BOne.StableRank

/-! Stable sorting on a short-word RAM without a permutation
primitive. The sort key includes the original position. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
namespace BOne.Round
open Word3 Word3.Ram
variable {X : Type} {r : ℕ} {C : Context X} {n : X → ℕ}
    {f : (x : X) → Fin (n x) → Fin r}
    {i j : (x : X) → Fin (n x)}

theorem compare_at (h : Series C f) (a : NatFast C (fun x => (i x).val))
    (b : NatFast C (fun x => (j x).val)) : Tests C (fun x => before (f x) (i x) (j x)) := by
  have v := h.read i a Fin.val
  have u := h.read j b Fin.val
  have e : Tests C (fun x => (f x (i x)).val = (f x (j x)).val) := v.eq u
  have l : Tests C (fun x => (f x (i x)).val < (f x (j x)).val) := v.lt u
  have k : Tests C (fun x => (i x).val < (j x).val) := a.lt b
  exact (l.not.and (e.and k).not).not.change fun x => by
    unfold before
    omega

theorem inverse (w : Width C n) (h : Series C f) (i : (x : X) → Fin (n x))
    (a : NatFast C (fun x => (i x).val)) :
    NatFast C (fun x => ((Tuple.sort (f x)).symm (i x)).val) := by
  refine NatFast.change (NatFast.sum (f:=fun x j => boolNat (before (f x) j (i x)))
    w.read w.short.tiny ?_) fun x => rank_address (f x) (i x)
  intro Y E π e j hj
  exact compare_at (i:=j) (j:=fun y => i (π y)) (h.pull e) hj (e.nat a)

theorem sorted (w : Width C n) (h : Series C f) (i : (x : X) → Fin (n x))
    (a : NatFast C (fun x => (i x).val)) :
    NatFast C (fun x => (Tuple.sort (f x) (i x)).val) := by
  refine NatFast.change (NatFast.sum (f:=fun x j =>
    if ((Tuple.sort (f x)).symm j).val = (i x).val then j.val else 0)
    w.read w.short.tiny ?_) fun x => sorted_address (f x) (i x)
  intro Y E π e j hj
  have b := inverse (w.pull e) (h.pull e) j hj
  have t : Tests E (fun y => ((Tuple.sort (f (π y))).symm (j y)).val = (i (π y)).val) :=
    b.eq (e.nat a)
  exact NatFast.ite t hj (.const _ 0)

end BOne.Round
