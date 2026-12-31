import RP.SF165.Ledger.Hits
import RP.SF165.Ledger.Grade

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {U W J C : Finset V} {i j : Mask D} {d : D}
    {n b : ℕ} [prec : Era.Season.Precision]

variable [DecidableEq D] {c : Season.Scene g P F h Y T} {L : Supply.ListOf D}
    {s₀ w : Mask D → ℚ} {A : Rate.Atlas}

namespace Role
open Supply.Grades

theorem cost_rate (hg : Graded n) : chargeFactor n * Season.tiny ≤ Cfg.ε := by
  have h₁ := grade_small hg
  have h₂ := n_small hg
  have h₃ := cost_small hg
  norm_num [chargeFactor,Cfg.δ,Cfg.ε,maxSubs]
  linarith only [h₁,h₂,h₃]

theorem lost (c : Season.Scene g P F h Y T) (ho : Offered g P h L n) (hg : Graded n) :
    ∑ i ∈ losses c L,g.publicTime P h i ≤ Cfg.ε*g.bill F :=
  (total_errors c ho).trans (mul_le_mul_of_nonneg_right (cost_rate hg) (g.bill_nn _))

def trueDebit (c : Season.Scene g P F h Y T) (L : Supply.ListOf D)
    (s₀ w : Mask D → ℚ) (i : Mask D) (u : Rate.Action) :=
  rateDebt g P h s₀ w i * u.v + g.publicTime P h i * truePrice c L i u


theorem role_bound (c : Season.Scene g P F h Y T) (L : Supply.ListOf D)
    (hs : Supply.Stated g P h s₀) (A : Rate.Atlas) (u : Row g P h) (k : Rate.Index) :
    let z := (board g P h L s₀).act A u k
    Smooth.Market.role (schedule c L) u z ≤ truePrice c L u.val z +
      (if extra c L u.val then 10 else 0) := by
  intro z
  by_cases he : extra c L u.val
  · have h₁ : -5 ≤ z.K ∧ z.K ≤ 5 ∧ -5 ≤ z.D ∧ z.D ≤ 5 ∧ -5 ≤ z.N ∧ z.N ≤ 5 :=
      Smooth.Market.bound (valid c.history hs L) A u k
    obtain ⟨hK,hK',hD,hD',hN,hN'⟩ := h₁
    rw [ite_eq_left he]
    have h₂ : Smooth.Market.role (schedule c L) u z ≤ 5 := by
      unfold Smooth.Market.role
      split_ifs <;> assumption
    have h₃ : -5 ≤ truePrice c L u.val z := by
      unfold truePrice
      split_ifs <;> assumption
    linarith only [h₂,h₃]
  · rw [ite_eq_right he,only_extra he,add_zero]

theorem convert (c : Season.Scene g P F h Y T) (L : Supply.ListOf D)
    (hs : Supply.Stated g P h s₀) (A : Rate.Atlas) (w : Mask D → ℚ)
    (z : Row g P h → Rate.Index) :
    let a := fun i => (board g P h L s₀).act A i (z i)
    (∑ i,pointDebit g P h s₀ w (schedule c L) i (a i)) ≤
      (∑ i,trueDebit c L s₀ w i.val (a i)) + 10*(∑ i ∈ losses c L,g.publicTime P h i) := by
  intro a
  unfold losses
  rw [sum_filter,← sum_attach (g.labels P h) (fun i =>
    if extra c L i then g.publicTime P h i else 0),mul_sum]
  change _ ≤ _ + (∑ i : Row g P h, _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hx : Smooth.Market.role (schedule c L) i (a i) ≤ truePrice c L i.val (a i) +
      (if extra c L i.val then 10 else 0) := role_bound c L hs A _ _
  have hm := mul_le_mul_of_nonneg_left hx (g.public_nn P h i.val)
  unfold pointDebit trueDebit
  by_cases he : extra c L i.val <;> simp [he] at hm ⊢ <;> linarith only [hm]

theorem allows (c : Season.Scene g P F h Y T) (ho : Offered g P h L n)
    (hg : Graded n) (hs : Supply.Stated g P h s₀) {v : ℚ}
    (ha : ∀ z,(board g P h L s₀).Sound z →
      (∑ i : Row g P h,trueDebit c L s₀ w i.val ((board g P h L s₀).act A i (z i))) ≤ v) :
    Allows A g P h L s₀ w (v + 10*(Cfg.ε*g.bill F)) := by
  refine ⟨_,closed c L s₀,?_⟩
  intro z hz
  exact (convert c L hs A w z).trans (add_le_add (ha z hz)
    (mul_le_mul_of_nonneg_left (lost c ho hg) (by norm_num)))

end Role
end
end R65.Ledger
