import Word3.Place

/-! A price assigned to a finite set of sites uses one point of the
spectrum. The auxiliary site is selected in that same metric space. -/
noncomputable section
namespace Word3.Price
open OAI.LinearAlgebra.MatrixExponent Spectral
open scoped Classical NNReal

variable {F X : Type} [Field F] [MetricSpace X]
variable (A : Prices.Atlas F X)
variable {I : Type} [Fintype I] [DecidableEq I] [Nontrivial I]

theorem assigned (hp : Geom.AdmitsPrices F) (f : Rectangle.Point F) (hf : Monotone f) :
    ∃ (Y : Type) (_ : MetricSpace Y) (v : Fin 3 → Y) (o : Y) (A : Prices.Atlas F Y),
      A.price v = Tensor.values 1 (NNReal.toRealHom.comp f) ∧
      Near v o ∧ estimate v o ≤ 12737/10000 ∧
      (∀ i j, dist (v i) (v j) ≤ 1) := by
  have hf' := Rectangle.mono_real hf
  have h : Tensor.values 1 (NNReal.toRealHom.comp f) ∈ Tensor.ordinary F (Fin 3) 1 :=
    ⟨1,⟨zero_le_one,le_rfl⟩,_,hf',rfl⟩
  obtain ⟨Y,_,_,v,hC,A,hA⟩ := Routing.realize_atlas (Routing.spectralComparison F) h
  have h1 : A.price v 2 ≤ 1 := by
    rw [hA]
    have h2 : f 2 = 2 := by simpa using map_natCast f 2
    simp [Tensor.values, h2, (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have hd (i j : Fin 3) : dist (v i) (v j) = Rectangle.dist f i j := by
    rw [← A.wire, hA]
    simp only [Tensor.values, Rectangle.dist, Tensor.dist, one_mul]
  obtain ⟨o,ho,he⟩ := marked hp A hC v h1 hf hd
  exact ⟨Y,_,v,o,A,hA,ho,he,fun i j => (hd i j).le.trans (Rectangle.dist_bounds hf i j).2⟩

theorem product (v : I → X) {T U : Tensor F I} (ht : 1 ≤ T) (hu : 1 ≤ U) :
    A.price v (T*U) = A.price v T + A.price v U := by
  obtain ⟨d,f,_,hf,he⟩ := Diagonal.ordinary A v
  have h (V : Tensor F I) (hv : 1 ≤ V) : 0 < f V := by
    exact zero_lt_one.trans_le (show 1 ≤ f V by simpa using hf hv)
  rw [he]
  unfold Tensor.values
  rw [f.map_mul T U, Real.log_mul (h T ht).ne' (h U hu).ne']
  ring

theorem power (v : I → X) (T : Tensor F I) (n : ℕ) :
    A.price v (T^n) = n * A.price v T := by
  obtain ⟨d,f,_,_,he⟩ := Diagonal.ordinary A v
  rw [he]
  simp only [Tensor.values, map_pow, Real.log_pow]
  ring

omit [DecidableEq I] [Nontrivial I] in
theorem prod_le {T U : Tensor F I} (ht : 1 ≤ T) (hu : 1 ≤ U) : 1 ≤ T*U := by
  have h := Tensor.mul_le_mul_left _ _ T hu
  rw [mul_one] at h
  exact ht.trans h

omit [DecidableEq I] [Nontrivial I] in
theorem pow_le {T : Tensor F I} (ht : 1 ≤ T) (n : ℕ) : 1 ≤ T^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact prod_le ih ht

omit [Nontrivial I] in
theorem share_one {U : Finset I} (F : Type) [Field F] (h : U.Nonempty) :
    1 ≤ Tensor.shared F U 2 := by
  have k := Tensor.shared_mono F U h (show 1 ≤ 2 by decide)
  rwa [Tensor.shared_one] at k

end Word3.Price
