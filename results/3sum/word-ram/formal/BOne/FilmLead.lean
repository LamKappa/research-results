import BOne.FilmAdapt

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! Realize any prescribed finite list of supported leading rows.
No equality in the rank order is required at degeneration. -/
variable {I : Type} [Fintype I] {L R : I → ℕ} {K : Type} [Field K]
variable {W : Option I → Type} [∀ s, Fintype (W s)]

def clean (K : Type) [Field K] (D G : ∀ i, W i → ℕ) (x : ∀ i, W i) : K :=
  if (∑ i, D (some i) (x (some i))) = D none (x none) ∧
     (∑ i, G (some i) (x (some i))) = G none (x none) then 1 else 0

def orders (G : ∀ i, W i → ℕ) : ∀ i, W i → ℤ
  | none, x => G none x
  | some i, x => -(G (some i) x : ℤ)

omit [∀ s, Fintype (W s)] in
theorem orders_sum (G : ∀ i, W i → ℕ) (x : ∀ i, W i) :
    (∑ i, orders G i (x i)) =
      (G none (x none):ℤ) - ↑(∑ i, G (some i) (x (some i))) := by
  simp [orders,Fintype.sum_option,sub_eq_add_neg]

variable [Nonempty I] [DecidableEq I] [Infinite K]

theorem leading (f : Tensor K (Option I) →+* NNReal) (hf : Monotone f)
    (D G : ∀ i, W i → ℕ)
    (hx : ∀ i (x : W (some i)), G (some i) x < L i)
    (hy : ∀ i (x : W (some i)), G (some i) x < R i)
    (hw : ∀ i (x : W (some i)), D (some i) x + 2*G (some i) x+1 < L i + R i) :
    f (Profile.array (clean K D G)) ≤ f (polynomial K L) * f (polynomial K R) := by
  choose r hr using fun i x => Row.exists _ _ (hx i x) (hy i x) (hw i x)
  let v : (∀ i, W i) → Rows L R := fun x i => r i (x (some i))
  let B := fun (x : ∀ i, W i) => transformed K (v x) (D none (x none)) (G none (x none))
  have hk (x : ∀ i, W i) : (∑ i, (v x i).k) = ∑ i, G (some i) (x (some i)) :=
    sum_congr rfl fun i _ => (hr i _).2
  have hd (x : ∀ i, W i) : (∑ i, (v x i).degree) = ∑ i, D (some i) (x (some i)) :=
    sum_congr rfl fun i _ => (hr i _).1
  have hz (x) (h : B x ≠ 0) : 0 ≤ ∑ i, orders G i (x i) := by
    rw [orders_sum,sub_nonneg,←hk]
    exact_mod_cast nonzero K h
  have eq : clean K D G = grade (orders G) B := by
    funext x
    unfold clean grade
    simp only [orders_sum,sub_eq_zero, Nat.cast_inj,←hk,←hd]
    by_cases h : G none (x none) = ∑ i, (v x i).k
    · rw [ite_eq_left h]
      dsimp only [B]
      rw [h,on_grade]
      simp
    simp [h,Ne.symm h]
  rw [eq,←map_mul]
  refine (grade_price f hf B _ hz).trans (hf ?_)
  let M : ∀ i, W i → SitePair L R i → K
    | none,w => out K (D none w) (G none w)
    | some i,w => (r i w).localMap K
  exact restrict_pair L R K B M (fun x => eval K (v x) _ _)

end BOne.Filtration
