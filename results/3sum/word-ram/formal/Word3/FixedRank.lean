import Word3.Format

/-! Strict spectral comparison and a finite power. The cutoff does not
depend on any later input size. A diagonal restriction is unpacked into
ordinary scalar summands in a separate step. -/
noncomputable section
namespace Word3.Format
open OAI.LinearAlgebra.MatrixExponent Spectral
open scoped NNReal
variable {F : Type} [Field F]
variable {T : Tensor F (Fin 3)} {m e : ℕ}

theorem strict (hp : Geom.AdmitsPrices F) (h : Tensor.pad Unit T ≤ resources F m e)
    (f : Rectangle.Point F) (hf : Monotone f) :
    f T < f ((2^(width m e+1) : ℕ) : Tensor F (Fin 3)) := by
  rw [map_natCast]
  apply NNReal.coe_lt_coe.mp
  push_cast
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hv := (div_le_iff₀ h2).mp (score hp h f hf)
  rcases (NNReal.coe_nonneg (f T)).eq_or_lt with hzero|hpos
  · rw [← hzero]
    positivity
  apply (Real.log_lt_log_iff hpos (by positivity)).mp
  rw [Real.log_pow, Nat.cast_add,Nat.cast_one]
  linarith only [h2,hv]

theorem power_bound (hp : Geom.AdmitsPrices F) (h : Tensor.pad Unit T ≤ resources F m e) :
    ∃ C : ℕ, ∀ k : ℕ, T^k ≤ ((C * 2^((width m e+1)*k) : ℕ) : Tensor F (Fin 3)) := by
  let q := 2^(width m e+1)
  have hne : (q : Tensor F (Fin 3)) ≠ 0 := by
    intro hz
    have hq := (Tensor.natCast_le_iff (K := F) (S := Fin 3) q 0).mp (by simp [hz])
    exact (not_le_of_gt (show 0 < q by unfold q; positivity)) hq
  obtain ⟨C,hC⟩ := Spectrum.strictComparison Tensor.add_le_add_right Tensor.mul_le_mul_left
    Tensor.zero_le Tensor.one_le Tensor.exists_bound hne (strict hp h)
  refine ⟨C,fun k => ?_⟩
  rw [pow_mul, Nat.cast_mul, Nat.cast_pow]
  exact hC k

theorem fixed_power (hp : Geom.AdmitsPrices F) (h : Tensor.pad Unit T ≤ resources F m e) :
    ∃ k : ℕ, 0 < k ∧ T^k ≤ ((2^((width m e+2)*k) : ℕ) : Tensor F (Fin 3)) := by
  obtain ⟨C,hC⟩ := power_bound hp h
  let k := C + 1
  refine ⟨k,Nat.succ_pos _,(hC k).trans (Tensor.natCast_le ?_)⟩
  have hc : C ≤ 2^k := by
    exact (Nat.le_succ C).trans (Nat.lt_two_pow_self (n := k)).le
  rw [show (width m e+2)*k = k + (width m e+1)*k by ring, pow_add]
  exact Nat.mul_le_mul_right _ hc

end Word3.Format
