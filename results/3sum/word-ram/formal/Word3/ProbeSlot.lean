import Word3.ProbeTerms
import Word3.Post

/-! Expand a charged convolution slot against the actual record indices.
Equal labels and repeated records require no support-size assumption. -/
noncomputable section
set_option autoImplicit false
namespace Word3.Probe
open Offers Finset
open scoped Classical

variable {α S F D Y : Type} [Fintype D] [Fintype Y] [AddCommGroup D] [AddCommGroup Y]
    [DecidableEq D] [DecidableEq Y]

theorem slot_records (L : Lanes α S F D Y) (fa fb : α → ℤ) (x y : S × F) (d : D) (w : Y) :
    slot (mass L.left L.x fa x.1 x.2) (mass L.right L.y fb y.1 y.2) d w =
      ∑ a ∈ L.left, ∑ b ∈ L.right, if Indexed L x y d w a b then fa a * fb b else 0 := by
  rw [slot_neg]
  simp only [mass,sum_mul_sum]
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  conv_lhs =>
    arg 2; ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro b _
  rw [Fintype.sum_eq_single (L.x a).2.1]
  · rw [Fintype.sum_eq_single (L.x a).2.2]
    · have h1 : L.x a = ((x.1,x.2),((L.x a).2.1,(L.x a).2.2)) ↔ (L.x a).1 = x := by
        rw [Prod.eta,Prod.eta]
        exact ⟨congrArg Prod.fst,fun h => Prod.ext h rfl⟩
      have h2 : L.y b = ((y.1,y.2),(d-(L.x a).2.1,w-(L.x a).2.2)) ↔
          (L.y b).1 = y ∧ (L.x a).2.1 + (L.y b).2.1 = d ∧
            (L.x a).2.2 + (L.y b).2.2 = w := by
        rw [Prod.eta]
        constructor
        · intro h
          rw [h]
          simp
        · rintro ⟨h,hd,hw⟩
          exact Prod.ext h (Prod.ext (eq_sub_iff_add_eq'.mpr hd) (eq_sub_iff_add_eq'.mpr hw))
      simp only [h1,h2,Indexed,ite_mul,mul_ite,zero_mul,mul_zero,ite_and]
      split_ifs <;> grind
    · intro t ht
      have he : L.x a ≠ ((x.1,x.2),((L.x a).2.1,t)) := fun e =>
        ht (congrArg (fun x => x.2.2) e).symm
      simp [he]
  · intro s hs
    refine sum_eq_zero fun t _ => ?_
    have he : L.x a ≠ ((x.1,x.2),(s,t)) := fun e =>
      hs (congrArg (fun x => x.2.1) e).symm
    rw [ite_eq_right he,zero_mul]

end Word3.Probe
