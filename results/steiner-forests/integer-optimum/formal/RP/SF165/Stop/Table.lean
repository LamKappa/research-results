import RP.SF165.Stop.Quote

/-! All comparison quantities for one history use the same forest. The
middle columns are recut in true prices. The last slice uses the complete
unpartitioned supports of the same original trees. -/

namespace R65.Stop
noncomputable section
open Finset Clock
open scoped Classical

structure Line (V X : Type) where
  v : V
  j : V
  tails : Finset V
  credit : V → ℚ
  cost : ℚ
  loss : ℚ
  slack : ℚ
  one : ℚ
  two : ℚ
  cut : Offer V X

namespace Line

variable {V X : Type}

def d (a : Line V X) := ∑ v ∈ a.tails, a.credit v
def H (a : Line V X) (p : V → ℚ) := ∑ v ∈ a.tails, p v

structure Valid (a : Line V X) (Good : Offer V X → Prop)
    (S : Finset V) (p : V → ℚ) : Prop where
  loss_nn : 0 ≤ a.loss
  slack_nn : 0 ≤ a.slack
  two_nn : 0 ≤ a.two
  v_mem : a.v ∈ S
  j_mem : a.j ∈ S
  sub : a.tails ⊆ S
  credit_nn : ∀ i ∈ a.tails, 0 ≤ a.credit i
  credit_le : ∀ i ∈ a.tails, a.credit i ≤ p i
  openSet : a.cut.live ⊆ S
  tail : a.cut.tail = a.H p
  nonneg : ∀ y, 0 ≤ a.cut.gain y
  recut : ∃ l, Offer.Splice Good a.cut a.j a.tails p l (a.d - a.slack)

def last (a : Line V X) (A : Flow V X) (p : V → ℚ) (σ : ℚ) :=
  A.late a.v a.j a.tails p a.credit a.cost a.one a.two σ

end Line

structure Table (V X I : Type) where
  live : Finset V
  prize : V → ℚ
  earlyCredit : V → ℚ
  trees : Finset I
  line : I → Line V X

namespace Table
variable {V X I : Type} {A : Flow V X} {x : X} {P T : ℚ} {e : Exposure}
    {q : Table V X I}

def L (q : Table V X I) := ∑ i ∈ q.trees, (q.line i).loss
def D₁ (q : Table V X I) (T : ℚ) (e : Exposure) :=
  T + e.G - q.L - ∑ i ∈ q.live, q.earlyCredit i
def D₂ (q : Table V X I) := ∑ i ∈ q.trees, (q.line i).d
def Δ (q : Table V X I) := ∑ i ∈ q.trees, (q.line i).slack

def unspent (q : Table V X I) (A : Flow V X) := A.alone q.prize q.live
def base (q : Table V X I) (A : Flow V X) (T : ℚ) (e : Exposure) :=
  A.early q.live q.earlyCredit (T+e.G)
def middle (q : Table V X I) (A : Flow V X) (y : X) :=
  q.unspent A y - ∑ i ∈ q.trees, (q.line i).cut.gain y
def last (q : Table V X I) (A : Flow V X) (σ : ℚ) (y : X) :=
  ∑ i ∈ q.trees, (q.line i).last A q.prize σ y

structure Valid (q : Table V X I) (A : Flow V X) (x : X)
    (P T : ℚ) (e : Exposure) : Prop where
  initial : q.live ⊆ A.fresh x
  total : (∑ v ∈ q.live, q.prize v) = P
  trees : ∃ Good, Offer.Stable A Good ∧
    ∀ i ∈ q.trees, (q.line i).Valid Good q.live q.prize
  first : (∑ i ∈ q.trees, (q.line i).cost) = T + e.S1
  tail : (∑ i ∈ q.trees, (q.line i).H q.prize) = e.H P
  one : (∑ i ∈ q.trees, (q.line i).one) = e.X
  two : (∑ i ∈ q.trees, (q.line i).two) = e.H2
  whole : (∑ i ∈ q.trees, (q.line i).cut.amount) = P - (T+e.S1-q.L)
  degrees : q.D₁ T e ≤ q.D₂ - q.Δ + e.Ea/2 + e.H2 + e.H3

theorem Valid.signs (h : q.Valid A x P T e) : 0 ≤ q.L ∧ 0 ≤ q.D₂ ∧ 0 ≤ q.Δ := by
  obtain ⟨_,_,ha⟩ := h.trees
  exact ⟨sum_nonneg fun _ hi => (ha _ hi).loss_nn,
    sum_nonneg fun _ hi => sum_nonneg (ha _ hi).credit_nn,
    sum_nonneg fun _ hi => (ha _ hi).slack_nn⟩

theorem Valid.unspent (h : q.Valid A x P T e) (t n : ℕ) :
    (A.run t n x).eval (q.unspent A) = z n * P := by
  rw [Table.unspent,A.budget,A.all_new _ h.initial,h.total]

theorem Valid.early (h : q.Valid A x P T e) (t n : ℕ) :
    (A.run t n x).eval (q.base A T e) =
      z n * (T + e.G) + (1 - z n)*(q.D₁ T e + q.L) := by
  rw [base,A.early_quote h.initial,qz,D₁]
  ring

theorem Valid.late (h : q.Valid A x P T e) (t n : ℕ) {σ : ℚ} (hσ : 0 ≤ σ) :
    (A.run t n x).eval (q.last A σ) ≤
      z n*(T+e.S1) + (1-z n)*z n*(e.H P-q.D₂) -
      σ*(z n*e.X+(z n)^2*e.H2) := by
  obtain ⟨_,_,ha⟩ := h.trees
  unfold last
  rw [Mean.sum]
  have hb (i : I) (hi : i ∈ q.trees) :
      (A.run t n x).eval ((q.line i).last A q.prize σ) ≤
        z n*(q.line i).cost + (1-z n)*z n*((q.line i).H q.prize-(q.line i).d) -
        σ*(z n*(q.line i).one+(z n)^2*(q.line i).two) := by
    have hh := ha i hi
    exact A.late_quote (h.initial hh.v_mem) (h.initial hh.j_mem) (hh.sub.trans h.initial)
      hh.credit_le _ _ hh.two_nn hσ t n
  apply le_trans (sum_le_sum hb)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,h.first,h.tail,h.one,h.two,D₂,le_refl]

end Table

end
end R65.Stop
