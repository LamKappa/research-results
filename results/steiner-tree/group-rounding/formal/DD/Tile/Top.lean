import DD.Tile.Interpolation
/-! Top of a reduced tree, including the possible outside leaf. This is
the local *post-payment* lower bound, not a bound on optimum itself. -/
namespace DD.Tile
open Price
noncomputable section

theorem interval {t r : ℝ} (h : 0 ≤ r) (k : r ≤ t) :
    ∃ j : ℕ, j < 6 ∧ (j:ℝ)*t ≤ 6*r ∧ 6*r ≤ ((j+1:ℕ):ℝ)*t := by
  have w (j : ℕ) (hj : j < 6) (lo : (j:ℝ)*t ≤ 6*r) (hi : 6*r ≤ ((j+1:ℕ):ℝ)*t) :
      ∃ j : ℕ, j < 6 ∧ (j:ℝ)*t ≤ 6*r ∧ 6*r ≤ ((j+1:ℕ):ℝ)*t :=
    ⟨j,hj,lo,hi⟩
  rcases le_total (6*r) t with e|e
  · exact w 0 (by decide) (by simp;linarith) (by simpa using e)
  rcases le_total (6*r) (2*t) with g|g
  · exact w 1 (by decide) (by simpa using e) (by norm_num;exact g)
  rcases le_total (6*r) (3*t) with a|a
  · exact w 2 (by decide) (by norm_num;exact g) (by norm_num;exact a)
  rcases le_total (6*r) (4*t) with b|b
  · exact w 3 (by decide) (by norm_num;exact a) (by norm_num;exact b)
  rcases le_total (6*r) (5*t) with c|c
  · exact w 4 (by decide) (by norm_num;exact b) (by norm_num;exact c)
  exact w 5 (by decide) (by norm_num;exact c) (by norm_num;linarith)

def netRoot (p t r b : ℝ) :=
  p + L*t - tau*r + (L+tau)*max 0 (r-b) - b*h^2/2

theorem cherry_root {t r b : ℝ} (ht : 0 ≤ t) (hb : b ≤ 3/10*t) :
    t/100 ≤ netRoot (m*(t+r)+cherry*(t-r)) t r b := by
  unfold netRoot
  have a := le_max_left (0:ℝ) (r-b)
  have c := le_max_right (0:ℝ) (r-b)
  norm_num [cherry,m,B,δ,tau,L,h,s]
  linarith

set_option maxHeartbeats 900000 in
theorem root_ok (k : ℕ) (hk : k = 0 ∨ k = 22)
    {t r b : ℝ} (hr : 0 ≤ r) (rt : r ≤ t) (hb : b ≤ 3/10*t) :
    0 ≤ netRoot (price k t r) t r b - δ₃*r/2 := by
  have ht := hr.trans rt
  obtain ⟨j,hj,l,u⟩ := interval hr rt
  rw [netRoot,interpolate k j hj ht l u]
  have p := le_max_left (0:ℝ) (r-b)
  have q := le_max_right (0:ℝ) (r-b)
  have d : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases hk with rfl|rfl <;> rcases d with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [freePrice,readQ,dataTable,δ₃,tau,L,h,s] at l u ⊢ <;> linarith

theorem top {t r b : ℝ} {k : ℕ} (hk : k = 0 ∨ k = 22)
    (hr : 0 ≤ r) (rt : r ≤ t) (hb : b ≤ 3/10*t) {d : ℝ} (hd : d ≤ δ₃) :
    0 ≤ netRoot (price k t r) t r b - d*r/2 := by
  linarith [root_ok k hk hr rt hb,mul_le_mul_of_nonneg_right hd hr]

end
end DD.Tile
