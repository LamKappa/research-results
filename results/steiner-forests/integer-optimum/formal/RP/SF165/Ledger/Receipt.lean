import RP.SF165.Ledger.Desk
import RP.SF165.Sale.Fund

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

/-- Hidden proofs are quantified after a public failure. The physical
deletion vector is fixed *before* every price and every grade. -/
structure Receipt (A : Rate.Atlas) (g : Net V E D) (P F : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (d : D)
    (x : Exposure) (w : Mask D → ℚ) (hh : g.Progress P g.cost h) : Prop where
  bounded : ∀ i,0 ≤ w i ∧ w i ≤ Sale.refundCap*g.publicTime P h i
  removal : Pricing.removal g P F w
  payout : ∀ s, Supply.Stated g P h s →
    Supply.Rejected g P h d s (desk g P h hp).tol →
      ∃ fees : (Supply.spread hh d).Idx → ℚ,
        (∀ z : (Supply.spread hh d).Idx, let b := Supply.contents hh d z
          Allows A g P h b s w (fees z)) ∧
        Supply.averageLevel (Supply.spread hh d) id fees ≤ required (g.volume h P) (g.bill F) x

variable {hh : g.Progress P g.cost h}

theorem Receipt.valid (a : Receipt A g P F h hp d x w hh) :
    (desk g P h hp).Correct (server A g P h hp d) w
      (burden (g.volume h P) (g.bill F) x) (Pricing.accepted g P h) := by
  refine ⟨fun _ hs _ he => test_ok hh hs he,fun i _ => a.bounded i,?_⟩
  intro s hs he
  let S := (desk g P h hp).shown s
  let W := adjust g P h S
  have hw : Supply.Stated g P h W := adjust_valid _
  have same (i) (hi : i ∈ g.labels P h) : W i = S i := adjust_eq (shown hs) hi
  obtain ⟨fees,hf,hc⟩ := a.payout W hw (Supply.rejection hh hw (desk g P h hp).tol_pos.le he)
  refine ⟨fun _ hi => range_level A hh hw hi d,?_,?_⟩
  · intro i hi hm
    have ht : W i = Cfg.R := (same i hi).trans (min_eq_left hm)
    exact cap_level A hh hw hi d ht
  · apply le_trans _ (mul_le_mul_of_nonneg_left (price hh hw d fees hf hc) Cfg.p_pos.le)
    change (∑ i ∈ g.labels P h,Cfg.p*(S i*g.publicTime P h i-Cfg.r*w i)*
      level A g P h d W i) ≤ Cfg.p * ratioDebt A g P h d W w
    unfold ratioDebt rateDebt
    rw [mul_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro i hi
    exact (mul_assoc ..).trans (congrArg (fun t => Cfg.p*((t*g.publicTime P h i-Cfg.r*w i)*
      level A g P h d W i)) (same _ hi).symm)

theorem Receipt.local_ok (a : Receipt A g P F h hp d x w hh) (S : Finset E) :
    Sale.Local (issued A g P h hp d S) g P (g.publicTime P h) (g.volume h P) := by
  have ha := Sale.Desk.allowed_sales a.valid
  let D₀ := desk g P h hp
  let L := D₀.sales (server A g P h hp d)
  have hr : (1:ℚ) ≤ D₀.rounds := by exact_mod_cast D₀.rounds_pos
  unfold issued
  refine ⟨fun i => (ha _ (L.get_mem i)).2.2.2.2,?_,?_,?_,?_⟩
  · intro i hi
    have ht := ha _ (L.get_mem i)
    exact label_ne hh (ht.2.2.1 (ht.1.symm ▸ hi)) rfl
  · intro _
    exact (div_le_one D₀.rounds_Q).mpr hr
  · intro i
    rw [Pricing.count ha]
    by_cases hi : i ∈ g.labels P h
    · exact Sale.Desk.demand_cap a.valid hi
    rw [Auction.Desk.asked,←sum_get,sum_eq_zero]
    · rw [zero_div];exact Sale.cap_pos.le
    · intro j _
      exact ite_eq_right (fun h' => hi ((ha _ (L.get_mem j)).2.2.1 h'))
  · rw [Pricing.value ha]
    have hc := Sale.Desk.cost_cap a.valid
    rw [desk_total hh hp] at hc
    exact hc

theorem Receipt.gain (a : Receipt A g P F h hp d x w hh) (hf : g.Minimal P F) (S : Finset E) :
    let m := issued A g P h hp d S
    Cfg.p*x.award + Cfg.p*m.C g - Sale.J*m.earned w ≤
      2*Cfg.u*(g.bill F - g.volume h P) + Cfg.ν*g.bill F := by
  have he := Sale.Desk.normalized a.valid
  rw [desk_total hh hp] at he
  have ha := Sale.Desk.allowed_sales a.valid
  dsimp only [issued]
  rw [Pricing.value ha,Pricing.gain ha]
  change Cfg.p*x.award + Cfg.p*(Sale.totalCost _ / _) - Sale.J*(Sale.totalRefund w _ / _) ≤ _
  rw [add_sub_assoc]
  have ht := (g.vol_cover hh g.nn (g.covers_true hf.serves)).trans_eq (g.value_true _)
  exact (add_le_add le_rfl he).trans (by
    rw [← add_assoc]
    exact slack (g.bill_nn _) ht x)

theorem Receipt.assembled (a : Receipt A g P F h hp d x w hh) (hf : g.Minimal P F) (S : Finset E) :
    Procurement (g.volume h P) (g.bill F)
      ((Sale.combine (issued A g P h hp d S) g (g.publicTime P h)).inc g P (g.bill F)) x :=
  Sale.funded hh hf (a.local_ok _) a.bounded a.removal (a.gain hf _)

end
end R65.Ledger
