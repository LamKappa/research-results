import RP.SF165.Ledger.Averages
import RP.SF165.Sale.Constants

namespace R65.Ledger
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {b : Supply.ListOf D} {i j : Mask D} {d : D}
    {s w : Mask D → ℚ} {τ : ℚ}


abbrev Posters (g : Net V E D) (P : Finset E) (h : History E) :=
  Finset (Smooth.Key (Row g P h))

def rateDebt (g : Net V E D) (P : Finset E) (h : History E) (s w : Mask D → ℚ) (i : Mask D) :=
  s i*g.publicTime P h i - Cfg.r*w i

def pointDebit (g : Net V E D) (P : Finset E) (h : History E) (s w : Mask D → ℚ)
    (B : Posters g P h) (i : Row g P h) (z : Rate.Action) :=
  rateDebt g P h s w i.val * z.v + g.publicTime P h i.val * Smooth.Market.role B i z

variable [QCode D] [DecidableEq D]

def bill (A : Rate.Atlas) (g : Net V E D) (P : Finset E) (h : History E)
    (b : Supply.ListOf D) (s w : Mask D → ℚ) :=
  ∑ i ∈ g.labels P h,rateDebt g P h s w i*respond A g P h b s i

variable {A : Rate.Atlas} {v : ℚ}

/-- A table need only justify linear inequalities for compatible, simultaneous
posteriors. The time and grant paid on a row use a single actual action. -/
def Allows (A : Rate.Atlas) (g : Net V E D) (P : Finset E) (h : History E)
    (b : Supply.ListOf D) (s w : Mask D → ℚ) (v : ℚ) :=
  ∃ B : Posters g P h, Closure.Closed (board g P h b s).chain B ∧
    ∀ z,(board g P h b s).Sound z →
      (∑ i : Row g P h,pointDebit g P h s w B i ((board g P h b s).act A i (z i))) ≤ v

def residue := Cfg.σ + 2*Smooth.penalty

theorem settled (hh : g.Progress P g.cost h) (hs : Supply.Stated g P h s)
    (ha : Allows A g P h b s w v) :
    bill A g P h b s w ≤ v + residue*g.volume h P := by
  obtain ⟨B,hB,hg⟩ := ha
  have hx := Smooth.Market.shifted (valid hh hs b) A hB
    (fun i => rateDebt g P h s w i.val) hg
  rw [value_eq _ _ _ _ _ hh] at hx
  apply le_trans _ hx
  apply le_of_eq
  unfold bill
  rw [← sum_attach]
  apply sum_congr rfl
  intro i _
  rw [respond,dite_eq_left i.property]

omit [QCode D] [DecidableEq D] in
theorem switch {I X : Type} (L : Pricing.Levels g P h) (l : L.Idx → X)
    (U : Finset I) (q : I → ℚ) (f : X → I → ℚ) :
    (∑ i ∈ U,q i*Supply.averageLevel L l (fun a => f a i)) =
      Supply.averageLevel L l (fun a => ∑ i ∈ U,q i*f a i) := by
  simp only [Supply.averageLevel,Pricing.Panel.mean,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun _ _ => mul_left_comm ..

omit [QCode D] [DecidableEq D] in
theorem pay_level {X : Type} (L : Pricing.Levels g P h) (l : L.Idx → X)
    (f : X → ℚ) (fees : L.Idx → ℚ) (a : ℚ)
    (ha : ∀ i,f (l i) ≤ fees i+a) (hc : Supply.averageLevel L id fees ≤ v) :
    Supply.averageLevel L l f ≤ v + a := by
  have hm : L.panel.mean (fun i => fees (L.slot i) + a) ≤ v + a := by
    unfold Pricing.Panel.mean
    simp only [mul_add,sum_add_distrib,← sum_mul,L.panel.total,one_mul]
    exact add_le_add hc le_rfl
  exact le_trans (sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (ha (L.slot i)) (L.panel.positive i))) hm

variable [Fintype E]

def ratioDebt (A : Rate.Atlas) (g : Net V E D) (P : Finset E) (h : History E)
    (d : D) (s w : Mask D → ℚ) :=
  ∑ i ∈ g.labels P h,rateDebt g P h s w i*level A g P h d s i

theorem across_bill (hh : g.Progress P g.cost h) (A : Rate.Atlas) (d : D) (s w : Mask D → ℚ) :
    ratioDebt A g P h d s w = Supply.across g P h d (fun b => bill A g P h b s w) := by
  unfold ratioDebt level bill
  simp only [← Supply.agrees hh d]
  exact switch (Supply.spread hh d) (Supply.contents hh d) (g.labels P h)
    (rateDebt g P h s w) (fun b => respond A g P h b s)

theorem price (hh : g.Progress P g.cost h) (hs : Supply.Stated g P h s) (d : D)
    (fees : (Supply.spread hh d).Idx → ℚ)
    (ha : ∀ z : (Supply.spread hh d).Idx, let b := Supply.contents hh d z
      Allows A g P h b s w (fees z))
    (hc : Supply.averageLevel (Supply.spread hh d) id fees ≤ v) :
    ratioDebt A g P h d s w ≤ v + residue*g.volume h P := by
  rw [across_bill hh,← Supply.agrees hh d]
  exact pay_level (Supply.spread hh d) (Supply.contents hh d)
    (fun b => bill A g P h b s w) fees (residue*g.volume h P)
    (fun i => settled hh hs (ha i)) hc

end
end R65.Ledger
