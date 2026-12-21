import Word3.PriceBridge

/-! Normalization of the rectangular three-arm constraint. No trigonometric
parameterization, and no strict positivity assumption on the given arms. -/
noncomputable section
namespace Word3.Price

def distortion (u v w : ℝ) : ℝ :=
  u + v + w - u*v*w/(u*v+v*w+w*u)

theorem expand_side {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (bound : distortion u v w ≤ 1) :
    v+w ≤ S (v*w) (w*u) (u*v) / den (v*w) (w*u) (u*v) := by
  have hd := den_pos (mul_pos hv hw) (mul_pos hw hu) (mul_pos hu hv)
  have hS : 0 < S (v*w) (w*u) (u*v) := by unfold S; positivity
  have id : (v+w) * den (v*w) (w*u) (u*v) =
       distortion u v w * S (v*w) (w*u) (u*v) := by
    have hq : 0 < u*v+v*w+w*u := by positivity
    unfold distortion
    field_simp
    unfold den S
    ring
  rw [le_div_iff₀ hd, id]
  exact mul_le_of_le_one_left hS.le bound

theorem arms {Ω : Type} {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (bound : distortion u v w ≤ 1)
    {r s t : Ω → ℝ} (geo : Delivers (v+w) (w+u) (u+v) r s t)
    (p0 : ∃ o, r o = 0 ∧ s o = u+v ∧ t o = w+u)
    (p1 : ∃ o, r o = u+v ∧ s o = 0 ∧ t o = v+w)
    (p2 : ∃ o, r o = w+u ∧ s o = v+w ∧ t o = 0) :
    ∃ o, charge (v+w) (w+u) (u+v) (r o) (s o) (t o) ≤ 12737/10000 := by
  rcases hu.eq_or_lt with h|hu
  · obtain ⟨o,h0,h1,h2⟩ := p0
    refine ⟨o, ?_⟩
    simp [distortion, ← h] at bound
    unfold charge
    linarith
  rcases hv.eq_or_lt with h|hv
  · obtain ⟨o,h0,h1,h2⟩ := p1
    refine ⟨o, ?_⟩
    simp [distortion, ← h] at bound
    unfold charge
    linarith
  rcases hw.eq_or_lt with h|hw
  · obtain ⟨o,h0,h1,h2⟩ := p2
    refine ⟨o, ?_⟩
    simp [distortion, ← h] at bound
    unfold charge
    linarith
  have rot : ∀ a b c, distortion a b c = distortion b c a := by
    intro a b c
    unfold distortion
    rw [show a+b+c = b+c+a by ring,show a*b*c = b*c*a by ring,
        show a*b+b*c+c*a = b*c+c*a+a*b by ring]
  have Drot : ∀ a b c, den a b c = den b c a := by intros; unfold den; ring
  apply placed (mul_pos hv hw) (mul_pos hw hu) (mul_pos hu hv)
    (expand_side hu hv hw bound) _ _ geo
  · rw [Drot]
    exact expand_side hv hw hu ((rot u v w) ▸ bound)
  · rw [Drot,Drot (w*u)]
    exact expand_side hw hu hv ((rot w u v).symm ▸ bound)

end Word3.Price
