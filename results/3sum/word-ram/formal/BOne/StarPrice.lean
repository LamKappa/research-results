import BOne.SpectralStar

/-! Eliminate the scalar tensor altogether. A weighted distance
estimate on one CAT(0) extension of each point suffices. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 690000
open scoped Classical NNReal
namespace BOne
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction
open Word3 Word3.Format

def load {X : Type} [MetricSpace X] (a b : ℝ) (v : Fin 3 → X) (o : X) :=
  a * dist o (v 0) + b * dist o (v 1) + b * dist o (v 2)

def CenterBound (F : Type) [Field F] : Prop :=
  ∀ {X : Type} [MetricSpace X] [CompleteSpace X], CATZero X →
    ∀ (A : Prices.Atlas F X) (v : Fin 3 → X), A.price v 2 ≤ 1 →
    ∀ a b : ℝ, 0 < b → b ≤ a → a^2 < 2*b^2 →
      ∃ o : X, load a b v o ≤ Acute.diameter a b

namespace Cap
variable {F X : Type} [Field F] [MetricSpace X]

theorem wire_charge (A : Prices.Atlas F X) (z : Sites → X) (i j : Sites)
    {n : ℕ} (hn : 0 < n) :
    A.price z (Tensor.wire F i j n) =
      dist (z i) (z j) * (Real.log n / Real.log 2) := by
  obtain ⟨d,f,_,hf,he⟩ := Diagonal.ordinary A z
  have hd : dist (z i) (z j) = d * Tensor.dist f i j :=
    (A.wire z i j).symm.trans (congrFun he _)
  rw [he,Tensor.values,Tensor.price_wire f hf _ _ hn,Real.log_rpow (by positivity),hd]
  ring

theorem star_charge (A : Prices.Atlas F X) (v : Fin 3 → X) (o : X)
    {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    A.price (marks v o) (star F (n^a) (n^b) (n^b)) =
      load a b v o * (Real.log n / Real.log 2) := by
  have h0 := Tensor.one_le_wire F (main 0) aux (pow_pos hn a)
  have h1 := Tensor.one_le_wire F (main 1) aux (pow_pos hn b)
  have h2 := Tensor.one_le_wire F (main 2) aux (pow_pos hn b)
  rw [star,Price.product _ _ (Price.prod_le h0 h1) h2,Price.product _ _ h0 h1,
    wire_charge _ _ _ _ (pow_pos hn a),wire_charge _ _ _ _ (pow_pos hn b),
    wire_charge _ _ _ _ (pow_pos hn b),Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
  simp only [main,marks,aux,Sum.elim_inl,Sum.elim_inr,load]
  rw [dist_comm _ o,dist_comm (v 1) o,dist_comm (v 2) o]
  ring

theorem charge (h : CenterBound F) {n a b : ℕ} (hn : 2 ≤ n) (hb : 0 < b)
    (hle : b ≤ a) (hac : a^2 < 2*b^2) {T : Tensor F (Fin 3)}
    (ht : Tensor.pad Unit T ≤ star F (n^a) (n^b) (n^b)) (f : Rectangle.Point F)
    (hf : Monotone f) : (f T : ℝ) ≤ (n:ℝ)^Acute.diameter a b := by
  have hq : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
  have hn' : 0 < n := by omega
  have hp : Tensor.values 1 (NNReal.toRealHom.comp f) ∈ Tensor.ordinary F (Fin 3) 1 :=
    ⟨1,⟨zero_le_one,le_rfl⟩,_,Rectangle.mono_real hf,rfl⟩
  obtain ⟨Y,_,_,v,hC,A,hA⟩ := Routing.realize_atlas (Routing.spectralComparison F) hp
  have h1 : A.price v 2 ≤ 1 := by
    rw [hA]
    have h2 : f 2 = 2 := by simpa using map_natCast f 2
    simp [Tensor.values, h2, (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  obtain ⟨o,ho⟩ := h (Geom.comparison_cat hC) A v h1 a b (by exact_mod_cast hb)
    (by exact_mod_cast hle) (by exact_mod_cast hac)
  have hv : A.price v T ≤ load a b v o * (Real.log n / Real.log 2) := by
    change A.price (marks v o ∘ (Sum.inl : Fin 3 → Sites)) T ≤ _
    rw [A.place, Function.comp_apply, Tensor.place_inl, ← star_charge A v o hn']
    exact Diagonal.mono A _ ht
  rw [hA] at hv
  simp only [Tensor.values,one_mul,RingHom.comp_apply,NNReal.coe_toRealHom] at hv
  rcases (NNReal.coe_nonneg (f T)).eq_or_lt with hz | hp'
  · rw [←hz]
    positivity
  apply (Real.log_le_log_iff hp' (by positivity)).mp
  rw [Real.log_rpow (by positivity)]
  have hk : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have r := hv.trans (mul_le_mul_of_nonneg_right ho
    (div_nonneg (Real.log_pos hq).le hk.le))
  rw [←mul_div_assoc] at r
  exact (div_le_div_iff_of_pos_right hk).mp r

end Cap

theorem CenterBound.acute (h : CenterBound ℚ) : AcuteBound := by
  intro n a b hn hb hle hac X Y Z _ _ _ T hx hy hz
  have hn' : 0 < n := by omega
  obtain ⟨u,⟨d⟩⟩ := Cap.expand T (pow_pos hn' a) (pow_pos hn' b) (pow_pos hn' b)
    (Function.Embedding.nonempty_of_card_le (hx.trans_eq (Fintype.card_fin _).symm)).some
    (Function.Embedding.nonempty_of_card_le (hy.trans_eq (Fintype.card_fin _).symm)).some
    (Function.Embedding.nonempty_of_card_le (hz.trans_eq (Fintype.card_fin _).symm)).some
  exact Cap.comparison d (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega))
    (by unfold Acute.diameter; positivity)) (Cap.charge h hn hb hle hac (Cap.table_le u))

end BOne
