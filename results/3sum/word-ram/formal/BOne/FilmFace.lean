import BOne.FilmUniform

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! Two-sided pivot growth. Only constant factors are needed for
the ordered chord argument. -/
open Filter Topology
variable {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
variable [Field K] [Infinite K] (p : I) (f : Tensor K (Option I) →+* NNReal)
  (hf : Monotone f)

def spike (v : I → ℝ) (t : ℝ) (i : I) := if i=p then t else v i

omit [Fintype I] [Nonempty I] in
theorem spike_pos {v : I → ℝ} (hv : ∀ i, 0 < v i) {t : ℝ} (ht : 0 < t) :
    ∀ i, 0 < spike p v t i := by
  intro i
  unfold spike
  split
  · exact ht
  exact hv i

omit [DecidableEq I] in
theorem constants {v : I → ℝ} (hv : ∀ i, 0 < v i) :
    ∃ l u : ℝ, 0 < l ∧ 0 < u ∧ l ≤ 1 ∧ 1 ≤ u ∧ ∀ i, l ≤ v i ∧ v i ≤ u := by
  obtain ⟨x,_,hx⟩ := exists_min_image univ v univ_nonempty
  obtain ⟨y,_,hy⟩ := exists_max_image univ v univ_nonempty
  refine ⟨min 1 (v x),max 1 (v y),lt_min one_pos (hv _),one_pos.trans_le (le_max_left _ _),
    min_le_left _ _,le_max_left _ _,fun i => ?_⟩
  exact ⟨(min_le_right _ _).trans (hx i (mem_univ _)),
    (hy i (mem_univ _)).trans (le_max_right _ _)⟩

theorem grid {t : ℝ} (ht : 0 < t) (hb : t ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ (1:ℝ)/2 ≤ t*k ∧ t*k ≤ 1 := by
  let k := ⌊1/t⌋₊
  have hk : 1 ≤ k := (Nat.le_floor (by simpa using (one_le_div ht).mpr hb))
  have he := Nat.lt_floor_add_one (1/t)
  have hc : (k:ℝ) ≤ 1/t := Nat.floor_le (by positivity)
  have hs : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨k,hk,?_,by rw [mul_comm];exact (le_div_iff₀ ht).mp hc⟩
  have hw : 1/t ≤ (k:ℝ)*2 := le_trans he.le (by linarith only [hs])
  linarith only [(div_le_iff₀ ht).mp hw]

def quotient (a : ℝ) (v : I → ℝ) (t : ℝ) :=
  profile f (spike p v t) / t^(1-a)

include hf

theorem face {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ n : ℕ, 0 < n → (f (Tensor.shared K (old p) n):ℝ) = (n:ℝ)^a)
    {v : I → ℝ} (hv : ∀ i, 0 < v i) :
    ∃ c C : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      c ≤ quotient p f a v t ∧ quotient p f a v t ≤ C := by
  obtain ⟨l,u,hl,hu,hl1,hu1,hb⟩ := constants hv
  let R := (Fintype.card I:ℝ) * (((others p).card+1:ℝ)^a)
  have hR : 0 ≤ R := by unfold R;positivity
  refine ⟨l*((1:ℝ)/2)^a,2*u*R,by positivity,fun t ht ht' => ?_⟩
  obtain ⟨k,hk,hlo,hhi⟩ := grid ht ht'
  obtain ⟨low,high⟩ := uniform p f hf ha he hk
  have hs (i) : 0 < shape p k i := by
    unfold shape
    exact_mod_cast (show 0 < thin p k i by unfold thin;split <;>omega)
  have h1 : (l*t) • shape p k ≤ spike p v t := by
    intro i
    by_cases hi : i=p
    · simpa [hi,shape,thin,spike] using (mul_le_of_le_one_left ht.le hl1)
    simp only [Pi.smul_apply,smul_eq_mul,shape,thin,hi,↓reduceIte,spike]
    rw [mul_assoc]
    exact (mul_le_of_le_one_right hl.le hhi).trans (hb i).1
  have h2 : spike p v t ≤ (2*u*t) • shape p k := by
    intro i
    by_cases hi : i=p
    · simpa [hi,shape,thin,spike] using
        (le_mul_of_one_le_left ht.le (show 1 ≤ 2*u by linarith))
    simp only [Pi.smul_apply,smul_eq_mul,shape,thin,hi,↓reduceIte,spike]
    exact (hb i).2.trans (by linarith only [mul_le_mul_of_nonneg_left hlo hu.le])
  have hsc := scaling_polynomial f hf
  have ql : l*t*(k:ℝ)^a ≤ profile f (spike p v t) := by
    refine (mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ l*t)).trans ?_
    exact (hsc.scale_smul hs (by positivity : 0 < l*t)).symm.le.trans (hsc.scale_mono
      (fun i => mul_pos (by positivity) (hs i)) h1)
  have qu : profile f (spike p v t) ≤ (2*u*t)*(R*(k:ℝ)^a) := by
    refine (hsc.scale_mono (spike_pos p hv ht) h2).trans
      ((hsc.scale_smul hs (by positivity : 0 < 2*u*t)).le.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold R
    rw [mul_assoc]
    exact high
  have heq : t*(k:ℝ)^a = (t*k)^a * t^(1-a) := by
    rw [Real.mul_rpow ht.le (by positivity),mul_right_comm,
      ←Real.rpow_add ht,show a+(1-a)=1 by ring,Real.rpow_one]
  rw [quotient,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · refine le_trans ?_ ql
    rw [mul_assoc l t,heq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by norm_num) hlo ha) hl.le) (by positivity)
  refine qu.trans ?_
  rw [show 2*u*t*(R*(k:ℝ)^a) = 2*u*R*(t*(k:ℝ)^a) by ring,heq,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one (by positivity) hhi ha)

end BOne.Filtration
