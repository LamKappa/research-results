import BOne.PressMax

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8400
set_option maxHeartbeats 620000
open scoped Classical Topology
namespace BOne.Press
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Energy Finset Filter Filtration

/-! Interior pivot and interpolation on the closed upper graph. -/
variable {I K : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Field K] [Infinite K]
  {f : Tensor K (Option I) →+* NNReal} (p : I) {x y : I → ℝ} {a r s t : ℝ}

def Share (f : Tensor K (Option I) →+* NNReal) (a : ℝ) :=
  ∀ n : ℕ, 0 < n → (f (Tensor.shared K (old p) n):ℝ) = (n:ℝ)^a

variable (hf : Monotone f) (ha : 0 < a) (he : Share p f a)
include hf ha he

theorem Below.pivot (h : Below f x r) (hb : a < 1) : 0 < x p := by
  rcases (show 0 ≤ x p from h.nonneg p).eq_or_lt with hx|hx
  · exfalso
    let v (i : I) := x i + 1
    have hv (i) : 0 < v i := add_pos_of_nonneg_of_pos (h.nonneg i) one_pos
    obtain ⟨c,C,_,hh⟩ := face p f hf ha.le he hv
    have lim : Tendsto (fun u : ℝ => C*u^(1-a)) (𝓝[>] 0) (𝓝 0) := by
      have hl : ContinuousAt (fun u : ℝ => C*u^(1-a)) 0 := by
        apply continuousAt_const.mul
        exact continuousAt_id.rpow_const (.inr (sub_nonneg.mpr hb.le))
      simpa only [Real.zero_rpow (sub_pos.mpr hb).ne',mul_zero] using
        (hl.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
    have hz : r ≤ 0 := by
      apply ge_of_tendsto lim
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds one_pos)]
        with u hu h1
      have hp : 0 < u := hu
      have hs := (hh u hp (le_of_lt h1)).2
      rw [quotient,div_le_iff₀ (by positivity)] at hs
      apply le_trans (h.upper _ ?_) hs
      intro i
      by_cases h' : i=p
      · simpa [spike,h',←hx] using hp
      simp [spike,h',v]
    exact h.pos.not_ge hz
  exact hx

def mid (t r s : ℝ) := (1-t)*r+t*s

omit [Fintype I] [Nonempty I] [DecidableEq I] hf ha he in
theorem mid_pos (h : t ∈ Set.Icc (0:ℝ) 1) (hr : 0 < r) (hs : 0 < s) :
    0 < mid t r s := by
  rcases h.1.eq_or_lt with h0|h0
  · simpa [mid,←h0] using hr
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h.2) hr.le) (mul_pos h0 hs)

theorem Below.combine (hx : Below f x r) (hy : Below f y s) (hp : x p=y p)
    (ho : x ≤ y) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Below f (blend x y t) ((mid t (r^a⁻¹) (s^a⁻¹))^a) := by
  have h0 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h1 := ht.1
  have hm := mid_pos ht (Real.rpow_pos_of_pos hx.pos a⁻¹)
    (Real.rpow_pos_of_pos hy.pos a⁻¹)
  refine ⟨fun i => add_nonneg (mul_nonneg h0 (hx.nonneg i))
    (mul_nonneg h1 (hy.nonneg i)), Real.rpow_pos_of_pos hm _, ?_⟩
  intro z hz
  let e := z - blend x y t
  have ep (i) : 0 < e i := sub_pos.mpr (hz i)
  have ex (i) : x i < (x+e) i := lt_add_of_pos_right _ (ep i)
  have ey (i) : y i < (y+e) i := lt_add_of_pos_right _ (ep i)
  have zx (i) := (hx.nonneg i).trans_lt (ex i)
  have zy (i) := (hy.nonneg i).trans_lt (ey i)
  have q := ordered_concave p f hf ha he zx (show (x+e) p=(y+e) p by simp only [Pi.add_apply,hp])
    (show x+e ≤ y+e from fun i => add_le_add (ho i) le_rfl) ht
  have eq : blend (x+e) (y+e) t=z := by
    funext i
    simp only [e,blend,Pi.add_apply,Pi.sub_apply]
    ring
  rw [eq] at q
  have le : mid t (r^a⁻¹) (s^a⁻¹) ≤ (profile f z)^a⁻¹ := by
    apply le_trans _ q
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.pos.le
      (hx.upper _ ex) (by positivity)) h0)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.pos.le (hy.upper _ ey) (by positivity)) h1)
  have hz' (i) := (show 0 ≤ blend x y t i from add_nonneg (mul_nonneg h0 (hx.nonneg i))
    (mul_nonneg h1 (hy.nonneg i))).trans_lt (hz i)
  exact (Real.rpow_le_rpow hm.le le ha.le).trans_eq
    (Real.rpow_inv_rpow (profile_pos hf hz').le ha.ne')

end BOne.Press
