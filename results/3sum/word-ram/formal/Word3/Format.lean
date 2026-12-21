import Word3.PriceLaws

/-! The three ordinary legs are A,C,B, followed by a singleton auxiliary
site. M = 40000m. Each shared label may have up to e additional bits.
All tensor powers here denote Kronecker products at the same sites. -/
noncomputable section
namespace Word3.Format
open OAI.LinearAlgebra.MatrixExponent Spectral
open Word3.Price
open scoped Classical

abbrev Sites := Fin 3 ⊕ Unit
abbrev aux : Sites := Sum.inr ()
abbrev main (i : Fin 3) : Sites := Sum.inl i
def two (i : Fin 3) : Finset Sites := {main i, aux}
def three (i j : Fin 3) : Finset Sites := {main i, main j, aux}

variable {F X : Type} [Field F] [MetricSpace X]

def marks (v : Fin 3 → X) (o : X) : Sites → X := Sum.elim v (fun _ => o)

def factor (F : Type) [Field F] (U : Finset Sites) (w : ℕ) :=
  (Tensor.shared F U 2)^w

def resources (F : Type) [Field F] (m e : ℕ) : Tensor F Sites :=
  factor F (three 0 1) (15160*m+e) *
  factor F (three 0 2) (11408*m+e) *
  factor F (three 1 2) (10618*m+e) *
  factor F (two 0) (4444*m+e) *
  factor F (two 1) (24838*m+e) *
  factor F (two 2) (19604*m+e)

theorem shared_le (F : Type) [Field F] (U : Finset Sites) (hn : U.Nonempty)
    {k w : ℕ} (hk : k ≤ 2^w) : Tensor.shared F U k ≤ factor F U w := by
  have h := Tensor.shared_mono F U hn hk
  apply h.trans_eq
  clear h hk
  induction w with
  | zero => simp [factor, Tensor.shared_one]
  | succ n ih =>
    rw [pow_succ, Tensor.shared_mul]
    rw [ih, factor, factor, pow_succ]

def Charged (A : Prices.Atlas F X) (z : Sites → X) (T : Tensor F Sites) (c : ℝ) :=
  1 ≤ T ∧ A.price z T ≤ c

variable {A : Prices.Atlas F X} {z : Sites → X} {T U : Tensor F Sites} {a b : ℝ}

theorem Charged.mul (h : Charged A z T a) (k : Charged A z U b) :
    Charged A z (T*U) (a+b) :=
  ⟨Price.prod_le h.1 k.1, (Price.product _ _ h.1 k.1).trans_le (add_le_add h.2 k.2)⟩

theorem charge_two (A : Prices.Atlas F X) (v : Fin 3 → X) (o : X)
    (i : Fin 3) (n : ℕ) :
    Charged A (marks v o) (factor F (two i) n) ((n : ℝ)*dist o (v i)) := by
  refine ⟨Price.pow_le (share_one F (U := two i) (by simp [two])) _, ?_⟩
  rw [factor, Price.power, ← Diagonal.shared A (U := two i) (by simp [two])]
  simp only [two, Finset.image_insert, Finset.image_singleton, Diagonal.pair]
  change (n:ℝ) * dist (v i) o ≤ _
  rw [dist_comm]

theorem charge_three (hp : Geom.AdmitsPrices F) (A : Prices.Atlas F X) (v : Fin 3 → X)
    (o : X) (i j : Fin 3) (n : ℕ) :
    Charged A (marks v o) (factor F (three i j) n)
       ((n : ℝ) * ((dist (v i) (v j) + dist o (v i) + dist o (v j))/2)) := by
  refine ⟨Price.pow_le (share_one F (U := three i j) (by simp [three])) _, ?_⟩
  rw [factor, Price.power, ← Diagonal.shared A (U := three i j) (by simp [three])]
  simp only [three, Finset.image_insert, Finset.image_singleton]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
  obtain ⟨P,hP⟩ := hp A
  have h := P.triangle (v i) (v j) o
  rw [hP, dist_comm (v j) o] at h
  change Diagonal.cost A {v i,v j,o} ≤ _
  linarith only [h]

def width (m e : ℕ) := 50948*m+8*e

theorem bill (hp : Geom.AdmitsPrices F) (A : Prices.Atlas F X) (v : Fin 3 → X)
    (o : X) (ho : Near v o) (he : estimate v o ≤ 12737/10000)
    (hv : ∀ i j, dist (v i) (v j) ≤ 1) (m e : ℕ) :
    A.price (marks v o) (resources F m e) ≤ (width m e : ℝ) := by
  have h₀ := charge_three hp A v o 0 1 (15160*m+e)
  have h₁ := h₀.mul (charge_three hp A v o 0 2 (11408*m+e))
  have h₂ := h₁.mul (charge_three hp A v o 1 2 (10618*m+e))
  have h₃ := h₂.mul (charge_two A v o 0 (4444*m+e))
  have h₄ := h₃.mul (charge_two A v o 1 (24838*m+e))
  have h₅ := h₄.mul (charge_two A v o 2 (19604*m+e))
  apply h₅.2.trans
  obtain ⟨h0,h1,h2⟩ := ho
  unfold estimate charge at he
  rw [dist_comm (v 2) (v 0)] at he
  unfold width
  push_cast
  have hm : 0 ≤ (m:ℝ) := by positivity
  have he' : 0 ≤ (e:ℝ) := by positivity
  linarith only [he', mul_le_mul_of_nonneg_left he hm, mul_le_mul_of_nonneg_left h0 he',
    mul_le_mul_of_nonneg_left h1 he',mul_le_mul_of_nonneg_left h2 he',
    mul_le_mul_of_nonneg_left (hv 0 1) he',mul_le_mul_of_nonneg_left (hv 0 2) he',
    mul_le_mul_of_nonneg_left (hv 1 2) he']

theorem score (hp : Geom.AdmitsPrices F) {m e : ℕ} {T : Tensor F (Fin 3)}
    (h : Tensor.pad Unit T ≤ resources F m e) (f : Rectangle.Point F) (hf : Monotone f) :
    Real.log (f T : ℝ) / Real.log 2 ≤ (width m e : ℝ) := by
  obtain ⟨Y,_,v,o,A,hA,ho,he,hv⟩ := assigned hp f hf
  have ht := (Diagonal.mono A (marks v o) h).trans (bill hp A v o ho he hv m e)
  have k : A.price v T ≤ (width m e : ℝ) := by
    change A.price (marks v o ∘ (Sum.inl : Fin 3 → Sites)) T ≤ _
    rw [A.place, Function.comp_apply, Tensor.place_inl]
    exact ht
  rw [hA] at k
  simpa only [Tensor.values,one_mul,RingHom.comp_apply, NNReal.coe_toRealHom] using k

end Word3.Format
