import RP.SF167.Rows

/-! A bounded system of rational inequalities can be checked at points
where the tight rows have trivial common kernel. This elementary version
returns a finite convex decomposition and uses no imported LP oracle. -/
namespace R65.Rate.Graph
open Finset
noncomputable section
open scoped Classical

structure Poly (K E : Type) where
  lin : K → (E → ℚ) →ₗ[ℚ] ℚ
  rhs : K → ℚ

namespace Poly
variable {K E : Type} (P : Poly K E)
def Good (x : E → ℚ) := ∀ i, P.rhs i ≤ P.lin i x
def Ray (x d : E → ℚ) := ∀ i, P.rhs i = P.lin i x → P.lin i d = 0
def Rigid (x : E → ℚ) := ∀ d, P.Ray x d → d = 0
def Bounded := ∀ d, d ≠ 0 → ∃ i, P.lin i d < 0

variable [Fintype K]
def slack (x : E → ℚ) := univ.filter fun i => P.rhs i < P.lin i x

variable {P} {x d : E → ℚ}

theorem advance (b : P.Bounded) (hx : P.Good x) (hd : P.Ray x d) (hn : d ≠ 0) :
    ∃ t : ℚ, 0 < t ∧ P.Good (x+t • d) ∧ P.slack (x+t • d) ⊂ P.slack x := by
  let neg := univ.filter fun i => P.lin i d < 0
  obtain ⟨i,hi⟩ := b d hn
  obtain ⟨j,hj,hmin⟩ := neg.exists_min_image
    (fun i => (P.lin i x-P.rhs i)/(-P.lin i d)) ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let t := (P.lin j x-P.rhs j)/(-P.lin j d)
  have hjd := (mem_filter.mp hj).2
  have hjx := (hx j).lt_of_ne fun he => hjd.ne (hd j he)
  have ht : 0 < t := div_pos (sub_pos.mpr hjx) (neg_pos.mpr hjd)
  have he (i) : P.lin i (x+t • d) = P.lin i x+t*P.lin i d := by
    rw [map_add,map_smul,smul_eq_mul]
  refine ⟨t,ht,?_,?_,?_⟩
  · intro k
    rw [he]
    rcases lt_or_ge (P.lin k d) 0 with hk|hk
    · have h : t ≤ (P.lin k x-P.rhs k)/(-P.lin k d) :=
        hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩)
      linarith only [(le_div_iff₀ (neg_pos.mpr hk)).mp h]
    exact (hx k).trans (le_add_of_nonneg_right (mul_nonneg ht.le hk))
  · intro k hk
    refine mem_filter.mpr ⟨mem_univ _,(hx k).lt_of_ne ?_⟩
    intro h
    have hlt := (mem_filter.mp hk).2
    rw [he,hd k h,mul_zero,add_zero] at hlt
    exact hlt.ne h
  intro h
  have hlt := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ j,hjx⟩))).2
  have hjt : t*(-P.lin j d) = P.lin j x-P.rhs j :=
    div_mul_cancel₀ _ (neg_pos.mpr hjd).ne'
  rw [he] at hlt
  linarith only [hlt,hjt]

theorem reduce {x : E → ℚ} (b : P.Bounded) {F : (E → ℚ) → Prop}
    (blend : ∀ u v (t : ℚ), 0 ≤ t → t ≤ 1 → F u → F v → F (t • u+(1-t) • v))
    (point : ∀ u, P.Good u → P.Rigid u → F u)
    (hx : P.Good x) : F x := by
  by_cases h : P.Rigid x
  · exact point _ hx h
  unfold Rigid at h
  push Not at h
  obtain ⟨d,hd,hn⟩ := h
  have hm : P.Ray x (-d) := fun i hi => by rw [map_neg,hd i hi,neg_zero]
  obtain ⟨s,hs,h₁,lt₁⟩ := advance b hx hd hn
  obtain ⟨t,ht,h₂,lt₂⟩ := advance b hx hm (neg_ne_zero.mpr hn)
  have a := reduce b blend point h₁
  have c := reduce b blend point h₂
  have hp := add_pos hs ht
  have eq : (t/(s+t)) • (x+s • d)+(1-t/(s+t)) • (x+t • (-d)) = x := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul]
    field_simp
    ring
  exact Eq.mp (congrArg F eq) (blend _ _ (t/(s+t)) (div_nonneg ht.le hp.le) ((div_le_one hp).mpr (by linarith)) a c)
termination_by (P.slack x).card
decreasing_by all_goals first | exact card_lt_card lt₁ | exact card_lt_card lt₂

end Poly
end
end R65.Rate.Graph
