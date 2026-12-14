import Param.Prices

/-! Choose M first, then an arbitrarily fine grid. This avoids rounding
a square root and gives 3 M u ≤ 1 directly from N ≥ M. -/
noncomputable section
namespace OBP.Param

variable {r : ℕ} {η p C : ℝ}

theorem choose_grid (band : Band r η) (hp : p < ratio r) (M : ℕ) :
    ∃ d : Scale r η, p < d.ρ ∧ 3*(M:ℝ)*d.u ≤ 1 := by
  let t := 1 / ((r:ℝ)+1)
  let ρ := (max p 2 + ratio r)/2
  have h := max_lt hp (ratio_gt band.1)
  have hρ : ρ < ratio r := by unfold ρ; linarith
  have h2 : 2 < ρ := by unfold ρ; linarith [le_max_right p 2]
  have hpr : p < ρ := by unfold ρ; linarith [le_max_left p 2]
  have tp : 0 < t := by unfold t; positivity
  have gt : t < η := band.2.1
  have unt : ((r:ℝ)+1)*t = 1 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (max (M:ℝ) (max (3*(r:ℝ)+1)
    (max (3*t/(η-t)) (6*(r:ℝ)^2*(ratio r-1)*t/(ratio r-ρ)))))
  obtain ⟨hMN,hs⟩ := max_lt_iff.mp hN
  obtain ⟨hr,ht⟩ := max_lt_iff.mp hs
  obtain ⟨hc,hd⟩ := max_lt_iff.mp ht
  have hn : 0 < (N:ℝ) := (Nat.cast_nonneg M).trans_lt hMN
  let u := t/(N:ℝ)
  have hu : 0 < u := div_pos tp hn
  have hn' : (N:ℝ)*u = t := mul_div_cancel₀ _ hn.ne'
  have tiny : (3*(r:ℝ)+1)*u < t := by
    linarith only [hn',mul_lt_mul_of_pos_right hr hu]
  have cap : t+3*u ≤ η := by
    have hi : 3*u < η-t := by
      unfold u
      rw [← mul_div_assoc,div_lt_iff₀ hn]
      linarith only [(div_lt_iff₀ (sub_pos.mpr gt)).mp hc]
    linarith
  have slack : 6*(r:ℝ)^2*(ratio r-1)*u < ratio r-ρ := by
    unfold u
    rw [← mul_div_assoc,div_lt_iff₀ hn]
    linarith only [(div_lt_iff₀ (sub_pos.mpr hρ)).mp hd]
  refine ⟨⟨band,N,u,t,ρ,unt,hn'.symm,hu,tiny,cap,h2,hρ,slack⟩,hpr,?_⟩
  change 3*(M:ℝ)*u ≤ 1
  have hr3 : (3:ℝ) ≤ r := by exact_mod_cast band.1
  linarith only [mul_lt_mul_of_pos_right hMN hu,hn',mul_le_mul_of_nonneg_right hr3 tp.le,unt,tp]

theorem choose_stock (η : ℝ) (hp : p < ratio r) (C : ℝ) (m : ℕ) :
    ∃ M : ℕ, m ≤ M ∧ 2 ≤ (M:ℝ) ∧ p*M+C < 3*(M:ℝ) ∧
      ∀ d : Scale r η, C+2+2*d.plan.bonus ≤
        (M:ℝ)-d.plan.ρ-(d.plan.γ-d.plan.bonus)*(M-1) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max (m:ℝ) (max (2*(max C 0 + 1)) ((C+7)*den r)))
  obtain ⟨hm,h⟩ := max_lt_iff.mp hM
  obtain ⟨ha,hb⟩ := max_lt_iff.mp h
  have h2 : 2 ≤ (M:ℝ) := by linarith [le_max_right C 0]
  refine ⟨M,by exact_mod_cast hm.le,h2,?_,?_⟩
  · have hp' := hp.trans (ratio_lt r)
    linarith only [mul_lt_mul_of_pos_right hp' (show 0 < (M:ℝ) by linarith),ha,le_max_left C 0]
  intro d
  have hc : C+7 < M / den r := (lt_div_iff₀ (den_pos r)).mpr hb
  have id : (M:ℝ)-d.ρ-alpha r*(M-1) = M / den r + alpha r-d.ρ := by
    rw [alpha_id]
    ring
  simp only [Scale.plan,sub_sub_cancel]
  linarith only [id,d.bonus_hi,d.ap,d.low,ratio_lt r,hc]

end OBP.Param
