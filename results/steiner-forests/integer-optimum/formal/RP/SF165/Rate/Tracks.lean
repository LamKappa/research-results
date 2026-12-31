import RP.SF165.Rate.Shape

/-! Price-side consequences of the two-track position inequalities.
The combinatorial assignment of positions and actual retained owner are
intentionally parameters of these local estimates. -/
namespace R65.Rate
open Cfg

theorem spend_mono {c d : ℚ} (hc : c ≤ d) : spend c ≤ spend d := by
  unfold spend
  refine max_le_max (max_le_max ?_ ?_) (max_le_max ?_ (max_le_max ?_ le_rfl)) <;>
    linarith only [hc]

theorem spend_inequalities (c : ℚ) :
    rate ≤ spend c ∧
    (a+c)/2+rate/2 ≤ spend c ∧
    (a+c)+rate-pureBase ≤ spend c ∧
    3*((a+c)/2)/4 + rate ≤ spend c ∧
    3*((a+c)/2)/2 + 2*rate-pureBase ≤ spend c := by
  have a₀ : max ((a+c+rate)/2) (a/3+c+rate) ≤ spend c := le_max_left _ _
  have a₁ : max (3*(a+c)/8+rate) (max ((a+9*c)/12+2*rate) rate) ≤ spend c :=
    le_max_right _ _
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp a₀
  obtain ⟨h₃,hh⟩ := max_le_iff.mp a₁
  obtain ⟨h₄,h₅⟩ := max_le_iff.mp hh
  unfold pureBase
  exact ⟨h₅,by linarith only [h₁],by linarith only [h₂],by linarith only [h₃],
    by linarith only [h₄]⟩

theorem net_shore (c : ℚ) (M p : ℕ) (single : Bool)
    (hi : M = 1 ∧ 1 ≤ p ∨ 2 ≤ M) :
    (a+c)+((M:ℚ)+p-1+bit single)*rate ≤
      M*spend c+p*pureBase+bit single*((a+c)/2)/2 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := spend_inequalities c
  have hL : rate ≤ pureBase := by decide +kernel
  rcases hi with ⟨rfl,hp⟩|hm
  · have he := mul_le_mul_of_nonneg_left hL
      (sub_nonneg.mpr (show (1:ℚ) ≤ p by exact_mod_cast hp))
    cases single <;> simp [bit] <;> linarith only [h₂,h₄,he]
  have he := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg p)
  have hf := mul_le_mul_of_nonneg_left h₀
    (sub_nonneg.mpr (show (2:ℚ) ≤ M by exact_mod_cast hm))
  cases single <;> simp [bit] <;> linarith only [h₁,h₃,he,hf]

theorem regular_group (W : ℕ) (hw : 4 ≤ W) :
    2*a+((W:ℚ)-2)*rate ≤ W*pureBase := by
  have hL : rate ≤ pureBase := by decide +kernel
  have h := mul_le_mul_of_nonneg_left hL
    (sub_nonneg.mpr (show (4:ℚ) ≤ W by exact_mod_cast hw))
  linarith only [h,show 2*a+2*rate ≤ 4*pureBase by decide +kernel]

theorem position_floors :
    doc ≤ 2*a/3 ∧ due ≤ 2*a/3 ∧ 2*due ≤ 1 ∧ due+ex ≤ d ∧
    2*a+doc ≤ 3*φ ∧ 2*a+doc ≤ 2*φ+pureBase ∧ 2*a+doc ≤ a+2*pureBase ∧
    2*a = 3*pureBase ∧ a ≤ a+bonusMax-bonusFloor ∧ bonusMax ≤ a+bonusMax-bonusFloor ∧
    K ≤ 1+w ∧ 0 ≤ 1+w-2*o := by decide +kernel

theorem Permits.exception_ok {t : Role} {P : Plan} (hp : Permits t P) :
    P.exception := by
  obtain ⟨_,hc,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hL,hJ,_,hz,_⟩ := hp.shape
  have hx : 6+R*vmax+(a+K)/2+1/3+21/200 < 10 := by decide +kernel
  have hy : 6+R*vmax+(a+K) < 10 := by decide +kernel
  unfold Plan.exception Plan.half
  have aux {x y z : ℚ} (h : y < z-x) : x+y < z := by linarith only [h]
  apply aux
  exact max_lt (by linarith only [hc,hy])
    (max_lt (by linarith only [hc,hx,hJ]) (by linarith only [hc,hx,hL,hz]))

end R65.Rate
