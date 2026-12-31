import Word3.Signals
import BOne.Acute

/-!
A scalar rank certificate for an arbitrary three-factor coefficient
tensor. The character cap is real, with no ceiling or constant lost
when taking the infimum over Kronecker powers.
-/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 650000
open scoped Classical NNReal
namespace BOne.Cap
open OAI.LinearAlgebra OAI.LinearAlgebra.MatrixExponent Spectral
open Word3
abbrev Coeff := OAI.MatrixMultiplication.Foundation.Tensor

variable {X Y Z V : Type} {F : Type} [Field F] [Fintype V]

structure Realizes (T : Coeff F X Y Z) (g : (Fin 3 → V) → F) where
  x : X → V
  y : Y → V
  z : Z → V
  eq : ∀ i j k, T i j k = g ![x i,y j,z k]

variable {T : Coeff F X Y Z} {g : (Fin 3 → V) → F}

omit [Fintype V] in
theorem lift (e : Realizes T g) {i : ℕ}
    (x : Fin i → X) (y : Fin i → Y) (z : Fin i → Z) :
    OAI.MatrixMultiplication.Foundation.Tensor.power T i x y z =
      Decomposition.block g i ![e.x ∘ x, e.y ∘ y, e.z ∘ z] := by
  unfold OAI.MatrixMultiplication.Foundation.Tensor.power Decomposition.block
  apply Finset.prod_congr rfl
  intro t _
  rw [e.eq]
  congr 1
  funext a
  fin_cases a <;> rfl

theorem Realizes.rank (e : Realizes T g) {k r : ℕ}
    (h : Tensor.array g ^ k ≤ (r : Tensor F (Fin 3))) :
    OAI.MatrixMultiplication.Foundation.Tensor.RankAtMost (OAI.MatrixMultiplication.Foundation.Tensor.power T k) r := by
  obtain ⟨L,hL⟩ := Decomposition.read_rank h
  refine ⟨fun a i => L 0 (e.x ∘ i) a, fun a j => L 1 (e.y ∘ j) a,
    fun a t => L 2 (e.z ∘ t) a,?_⟩
  funext i j t
  rw [lift e, hL]
  simp [Fin.prod_univ_succ, OAI.MatrixMultiplication.Foundation.Tensor.rankOne, mul_assoc]

theorem find_gap {p q : ℝ} (hp : 1 ≤ p) (hq : p < q) :
    ∃ k r : ℕ, 0 < k ∧ 0 < r ∧ p^k < (r:ℝ) ∧ (r:ℝ) < q^k := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2:ℝ) ((one_lt_div hp').mpr hq)
  have hk' : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hk
    norm_num at hk
  rw [div_pow,lt_div_iff₀ (pow_pos hp' _)] at hk
  refine ⟨k,⌊p^k⌋₊+1,hk',Nat.succ_pos _,by simpa using Nat.lt_floor_add_one (p^k),?_⟩
  push_cast
  linarith only [Nat.floor_le (pow_pos hp' k).le,one_le_pow₀ hp (n:=k),hk]

variable [Fintype X] [Fintype Y]

theorem below_rank (T : Coeff F X Y Z) {k r : ℕ} (hk : 0 < k)
    (h : OAI.MatrixMultiplication.Foundation.Tensor.RankAtMost (OAI.MatrixMultiplication.Foundation.Tensor.power T k) r) :
    SpectralBooks.asymptoticRank T ^ k ≤ (r:ℝ) := by
  cases k with
  | zero => omega
  | succ i =>
    have hh := ciInf_le ⟨(0:ℝ),by rintro _ ⟨j,rfl⟩;positivity⟩ i
      (f := fun j : ℕ => (SpectralBooks.tensorRank (OAI.MatrixMultiplication.Foundation.Tensor.power T (j+1)):ℝ) ^
        ((j+1:ℝ)⁻¹))
    apply (pow_le_pow_left₀ (SpectralBooks.asymptoticRank_nonneg T) hh (i+1)).trans
    rw [←Nat.cast_add_one, Real.rpow_inv_natCast_pow (by positivity) (Nat.succ_ne_zero _)]
    exact Nat.cast_le.mpr (SpectralBooks.tensorRank_le_of_rankAtMost h)

theorem comparison (e : Realizes T g) {p : ℝ} (hp : 1 ≤ p)
    (h : ∀ f : Rectangle.Point F, Monotone f → (f (Tensor.array g) : ℝ) ≤ p) :
    SpectralBooks.asymptoticRank T ≤ p := by
  by_contra! hq
  obtain ⟨k,r,hk,hr,lo,hi⟩ := find_gap hp hq
  have pos : 0 < (r:ℝ) := by exact_mod_cast hr
  have hn : (r : Tensor F (Fin 3)) ≠ 0 := by
    intro hz
    exact hr.not_ge ((Tensor.natCast_le_iff (K:=F) (S:=Fin 3) r 0).mp (by simp [hz]))
  have ht (f : Rectangle.Point F) (hf : Monotone f) :
      f (Tensor.array g ^ k) < f (r : Tensor F (Fin 3)) := by
    rw [map_pow,map_natCast]
    apply NNReal.coe_lt_coe.mp
    push_cast
    exact (pow_le_pow_left₀ (NNReal.coe_nonneg _) (h f hf) k).trans_lt lo
  obtain ⟨C,hC⟩ := Spectrum.strictComparison Tensor.add_le_add_right Tensor.mul_le_mul_left
    Tensor.zero_le Tensor.one_le Tensor.exists_bound hn ht
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((C:ℝ)+1) ((one_lt_div pos).mpr hi)
  have hm' : 0 < m := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,pow_zero] at hm
    linarith only [hm, Nat.cast_nonneg (α:=ℝ) C]
  have hs : Tensor.array g ^ (k*m) ≤ ((C*r^m:ℕ) : Tensor F (Fin 3)) := by
    rw [pow_mul,Nat.cast_mul,Nat.cast_pow]
    exact hC m
  have hc := below_rank T (Nat.mul_pos hk hm') (e.rank hs)
  rw [Nat.cast_mul,Nat.cast_pow,pow_mul] at hc
  rw [div_pow,lt_div_iff₀ (pow_pos pos _)] at hm
  linarith only [hc,hm,pow_pos pos m]

end BOne.Cap
