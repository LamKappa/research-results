import RP.SF165.Sale.Auction

/- Adapted for C21 from RP/SF167/PriceGrowth.lean, SHA-256 bf2c9cf95b505b27cff4e25e10113087f92819c99c43a48205f4d2d62102911b. -/
namespace R65.Sale.Desk
open Finset
noncomputable section
variable {I : Type} (m : Desk I) {s w v : I → ℚ} {B : ℚ}

/-- On saturation the response in that coordinate is zero. No choice
of witness or comparator is supplied to the response routine. -/
def ideal (s v w : I → ℚ) (B : ℚ) :=
  m.weights v ∧ (∀ i ∈ m.keys, m.cap i ≤ s i → v i = 0) ∧
    m.account (m.shown s) v w ≤ B

theorem internal (h : m.ideal s v w B) : m.account s v w ≤ B := by
  apply le_trans _ h.2.2
  apply sum_le_sum
  intro i hi
  rcases le_total (m.cap i) (s i) with he|he
  · rw [h.2.1 i hi he,mul_zero,mul_zero]
  rw [shown,min_eq_right he]

theorem truncate_reply (hp : pricesOK m s) (hw : m.tight w) (h : m.ideal s v w B) :
    m.reply s (truncate ∘ v) w B := by
  constructor
  · intro i hi
    have hh := truncate_ok (h.1 i hi).1
    exact ⟨hh.1,hh.2.1.trans (h.1 i hi).2⟩
  apply le_trans _ (add_le_add_left (m.internal h) (ε*m.Y))
  rw [account,account,Y,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨_,hl,hu⟩ := truncate_ok (h.1 i hi).1
  have hb := mul_le_mul_of_nonneg_left (m.boundary hw hi).2 p_pos.le
  have hc : p*(r*w i-s i*m.y i) ≤ p*(ceiling*m.y i) := by
    linarith only [hb,mul_nonneg p_pos.le (mul_nonneg (hp i hi).1 (m.positive i hi).le)]
  have ht := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hl)
  have ht' := mul_le_mul_of_nonneg_left (show v i - truncate (v i) ≤ tick by linarith only [hu])
    (mul_nonneg p_pos.le (mul_nonneg posH.le (m.positive i hi).le))
  have hx := mul_le_mul_of_nonneg_right (show p*ceiling*tick ≤ ε by
    unfold ceiling tick
    have h := ref_pos
    field_simp
    norm_num [p,r,ε,Cfg.r,Cfg.p,Cfg.ε]) (m.positive i hi).le
  simp only [Function.comp_apply]
  linarith only [ht,ht',hx]

def grow (s v : I → ℚ) (i : I) := min ceiling (s i + m.step*v i)
theorem grow_ok (hs : pricesOK m s) (hv : m.weights v) : pricesOK m (m.grow s v) := by
  intro i hi
  exact ⟨le_min posH.le (add_nonneg (hs i hi).1 (mul_nonneg m.step_pos.le (hv i hi).1)),
    min_le_left ..⟩

theorem speed (s : I → ℚ) (hv : m.weights v) {i} (hi : i ∈ m.keys) :
    m.grow s v i ≤ s i + m.step*massCap :=
  (min_le_right ..).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hv i hi).2 m.step_pos.le) _)

theorem project_upper (s : I → ℚ) (hw : m.tight w) {i} (hi : i ∈ m.keys) :
    m.part (fun j => min ceiling (s j)) w i ≤ m.part s w i := by
  simp only [part]
  rcases le_total (s i) ceiling with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h]
  have hl := mul_le_mul_of_nonneg_right (m.boundary hw hi).2 (sub_nonneg.mpr h)
  have hq := mul_nonneg (m.positive i hi).le (sq_nonneg (s i - ceiling))
  linarith only [hl,hq]

theorem raise_one (s : I → ℚ) (hv : m.weights v) (hw : m.tight w)
    {i} (hi : i ∈ m.keys) :
    p*m.part (m.grow s v) w i ≤ p*m.part s w i +
      2*m.step*(p*(s i*m.y i-r*w i)*v i) + p*m.step^2*massCap^2*m.y i := by
  let raw := fun j => s j + m.step*v j
  apply (mul_le_mul_of_nonneg_left (m.project_upper raw hw hi) p_pos.le).trans
  have hk : (v i)^2 ≤ massCap^2 := by
    exact pow_le_pow_left₀ (hv _ hi).1 (hv _ hi).2 2
  have hh := mul_le_mul_of_nonneg_left hk
    (mul_nonneg (mul_nonneg p_pos.le (sq_nonneg m.step)) (m.positive i hi).le)
  unfold part raw
  linarith only [hh]

def growCharge (B : ℚ) := 2*m.step*(B+ε*m.Y) + p*m.step^2*massCap^2*m.Y
theorem raise_total (hw : m.tight w) (hv : m.reply s v w B) :
    p*m.pot (m.grow s v) w ≤ p*m.pot s w + m.growCharge B := by
  have h := sum_le_sum (s:=m.keys) (fun i hi => m.raise_one s hv.1 hw hi)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum] at h
  have h₁ := mul_le_mul_of_nonneg_left hv.2 (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) m.step_pos.le)
  unfold growCharge pot Y
  unfold account Y at h₁
  linarith only [h,h₁]

end
end R65.Sale.Desk
