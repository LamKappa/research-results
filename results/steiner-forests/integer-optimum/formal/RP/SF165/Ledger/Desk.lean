import RP.SF165.Ledger.Quote
import RP.SF165.Sale.PriceBound
import RP.SF165.Supply.Search
namespace R65.Ledger
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {b : Supply.ListOf D} {i j : Mask D} {d : D}
    {s w : Mask D → ℚ} {τ : ℚ}

variable [DecidableEq D] [QCode D] [QCode E] [QCode V] [Fintype E]
variable {A : Rate.Atlas} {x : Exposure} {S : Finset E} {hp : (g.labels P h).Nonempty}

/-- The same fixed cutoff and the same original demand IDs govern
both the success test and the accounting at a failure. -/
def desk (g : Net V E D) (P : Finset E) (h : History E) (hp : (g.labels P h).Nonempty) :
    Sale.Desk (Mask D) where
  keys := g.labels P h
  y := g.publicTime P h
  positive _ := Net.exposure_iff.mpr
  active := hp
  priority := Pricing.priority g P h

abbrev Machine (E D : Type) := Sale.Server (Mask D) (Bid E D)
def server (A : Rate.Atlas) (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (d : D) : Machine E D where
  test s := Supply.search g P h d (adjust g P h s) (desk g P h hp).tol
  level s := level A g P h d (adjust g P h s)

def issued (A : Rate.Atlas) (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (d : D) (S : Finset E) :=
  Pricing.book S ((desk g P h hp).sales (server A g P h hp d)) (desk g P h hp).rounds

def required (Y T : ℚ) (x : Exposure) :=
  (2+Cfg.w)*(T-Y) - x.award + (9/10^7:ℚ)*T

def burden (Y T : ℚ) (x : Exposure) :=
  Cfg.p * (required Y T x + residue*Y)

theorem slack {Y T : ℚ} (hT : 0 ≤ T) (hY : Y ≤ T) (x : Exposure) :
    Cfg.p*x.award + burden Y T x + 5*Cfg.ε*Y ≤ 2*Cfg.u*(T-Y) + Cfg.ν*T := by
  have he : Cfg.p*(9/10^7) + Cfg.p*residue + 5*Cfg.ε ≤ Cfg.ν := by
    norm_num [Cfg.p,residue,Cfg.σ,Smooth.penalty,Smooth.breadth,Smooth.length,Cfg.ε,Cfg.ν]
  have hh : 0 ≤ Cfg.p*residue + 5*Cfg.ε := by
    norm_num [Cfg.p,residue,Cfg.σ,Smooth.penalty,Smooth.breadth,Smooth.length,Cfg.ε]
  unfold burden required
  linarith only [mul_le_mul_of_nonneg_right he hT,
    mul_le_mul_of_nonneg_left hY hh,congrArg (· * (T-Y)) Cfg.pu]

omit [DecidableEq D] [QCode D] [QCode E] [QCode V] [Fintype E] in
theorem shown (hs : Sale.pricesOK (desk g P h hp) s) :
    Supply.Stated g P h ((desk g P h hp).shown s) :=
  fun i hi => ⟨le_min Sale.posQ.le (hs i hi).1,min_le_left ..⟩

omit [DecidableEq D] [QCode D] [QCode E] [QCode V] [Fintype E] in
theorem desk_total (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty) :
    (desk g P h hp).Y = g.volume h P := labels_sum hh

theorem test_ok (hh : g.Progress P g.cost h) (hs : Sale.pricesOK (desk g P h hp) s)
    {t : Pricing.Order E D}
    (he : (server A g P h hp d).test ((desk g P h hp).shown s) = some t) :
    (desk g P h hp).used s t ∧ Pricing.accepted g P h t := by
  have hm := adjust_valid (g:=g) (P:=P) (h:=h) ((desk g P h hp).shown s)
  obtain ⟨ha,hb,hc⟩ := Supply.success hh hm (desk g P h hp).tol_pos.le he
  have h₀ (i) (hi : i ∈ t.names) :
      Supply.awards g P h (adjust g P h ((desk g P h hp).shown s)) (desk g P h hp).tol i =
        (desk g P h hp).award s i := by
    unfold Supply.awards
    rw [adjust_eq (shown hs) (ha.2.2.1 hi)]
    rfl
  refine ⟨⟨ha.2.2.1,ha.2.2.2.1,?_,?_,?_⟩,ha⟩
  · rw [ha.2.1]
    exact g.bill_nn _
  · exact fun i hi => (hb i hi).trans_eq (h₀ i hi)
  · exact hc.trans_eq (sum_congr rfl h₀)

end
end R65.Ledger
