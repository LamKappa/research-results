import BOne.VariableGrid

/-! Sweep a grid but run the full body only at the counted points.
Each of the other tests still has nonzero cost. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
namespace BOne.Arrays
open Word3 Word3.Ram Finset
variable {X A : Type} {r : ℕ} {C : Context X}
    {P : X → Prop} [DecidablePred P] {a : X → ℤ} {S T d : X → ℕ}

theorem guarded (h : Scalar C S T a) (test : Tests C P) :
    Scalar C S (fun x => (if P x then T x else 0)+1) (fun x => if P x then a x else 0) := by
  refine Paid.cases test ?_ ?_
  · have e := C.enter P
    refine ((h.pull e).enlarge (W:=S ∘ Subtype.val) (fun _ => le_rfl) ?_).replace ?_
    · exact fun x => by simp only [Function.comp_apply,ite_eq_left x.property];omega
    · exact fun x _ => (ite_eq_left x.property).symm
  · have e := C.enter (fun x => ¬P x)
    refine Paid.enlarge (S:=fun _ => 1) (T:=fun _ => 1)
      ?_ (fun _ => h.large _) (fun _ => Nat.succ_pos _)
    refine paid (.const _ 1) ?_
    intro Y E π u i hi
    exact (Ram.Fast.const E 0).change fun y => (ite_eq_right (π y).property).symm

variable [Fintype A] {f : (x : X) → (Fin (d x) → A) → ℤ}
    {cost : (x : X) → (Fin (d x) → A) → ℕ}

theorem Cases.filter (h : Cases C d S cost f) (e : A ≃ Fin r) (hr : 0 < r)
    (w : Width C d) (U : (x : X) → Finset (Fin (d x) → A))
    [∀ x, DecidableEq (Fin (d x) → A)]
    (check : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      ∀ i : (y : Y) → Fin (d (π y)) → A, Series E (N:=d ∘ π) i →
        Tests E (fun y => i y ∈ U (π y))) :
    Scalar C (fun x => 1+(1+S x)) (fun x => 1+((∑ z ∈ U x, cost x z)+4*r^d x))
      (fun x => ∑ z ∈ U x, f x z) := by
  let g := fun x z => if z ∈ U x then f x z else 0
  let t := fun x z => (if z ∈ U x then cost x z else 0)+1
  have q : Cases C d S t g := by
    intro Y E π b i hi
    exact guarded (h b i hi) (check b i hi)
  refine ((q.sum e hr w).enlarge (fun _ => le_rfl) ?_).replace ?_
  · intro x
    apply le_of_eq
    dsimp only [t]
    simp only [show ∀ n : ℕ, n+1+3 = n+4 from fun _ => rfl]
    rw [sum_add_distrib,←sum_filter,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,
      smul_eq_mul,filter_mem_eq_inter,univ_inter,Nat.mul_comm _ 4,Fintype.card_congr e,Fintype.card_fin]
  · intro x _
    simp only [single,g,←sum_filter,filter_mem_eq_inter,univ_inter]

end BOne.Arrays
