import RP.SF167.TimedLinks
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {P Q H K : Finset E} {h : History E}
variable {Z L K' U' : Finset (TrialID V E)} {i' : TrialID V E}
variable {Y : ℚ}

theorem group_price (h1 : g.Groups P h S p Z K' Y) :
    g.ghostBill h P K' + g.overlay.rent (Z ∪ K') p = Y := by
  induction h1 with
  | done => simp [ghostBill,rent_zero]
  | @step P i t h S B p Z L K Y ht ha hs hz hp hu hc hh ih =>
    have new := Groups.step ht ha hs hz hp hu hc hh
    have hpay : ∀ a ∈ L, g.virtualFee h (insert i P) a = 0 :=
      fun _ hi => g.fee_past (mem_filter.mp (hu hi)).2.2.2.2.2 h
    have hwait := g.group_wait new
    have hrank :
        ((L ∪ K).card:ℚ) + (g.overlay.spread (Z ∪ (L ∪ K)) S:ℚ) =
        (g.overlay.spread Z S:ℚ) := by
      exact_mod_cast g.group_rank new (Subset.refl _)
    obtain ⟨hpos,h0,_⟩ := g.prize_balance (g.group_roster hh)
    unfold waiting at hwait
    rw [g.virtual_add,hwait,g.ghost_union hpay,
      g.overlay.rent_pay ht hpos (fun _ hn => h0 _ (fun e => hn (hs e)))]
    rw [union_assoc] at ih
    linarith only [ih,congrArg (fun x : ℚ => 2*t*x) hrank]

def trialFee (h : History E) (P : Finset E) (p : V → ℚ) (Z : Finset (TrialID V E)) :=
  g.ghostBill h P Z + g.overlay.rent Z p

theorem original_trial (h1 : g.Groups P h S p (realIds V (P ∪ F)) K' Y) :
    let H := realIds V (P ∪ F) ∪ K'
    g.ready P h p H ∧ g.realBill P H ≤ g.bill F ∧ g.trialFee h P p H = Y ∧
    Y ≤ g.volume h P := by
  intro H
  have hdate := g.group_dates h1
  refine ⟨?_,?_,?_,g.group_volume h1⟩
  · intro a ha
    rcases mem_union.mp ha with hre|hv
    · intro hc
      rcases a with e|q
      · contradiction
      exact (fake_not_real hre).elim
    · exact (hdate _ hv).2.2.2.2
  · have he : g.realBill P H = g.realBill P (realIds V (P ∪ F)) := by
      symm
      apply sum_subset subset_union_left
      intro j hj hn
      have hR := (hdate _ ((mem_union.mp hj).resolve_left hn)).1
      rcases j with e|q
      · contradiction
      rfl
    exact he.trans_le (g.real_charge P F)
  · have hz : ∀ a ∈ realIds V (P ∪ F), g.virtualFee h P a = 0 := by
      intro a ha
      rcases a with e|q
      · rfl
      exact (fake_not_real ha).elim
    unfold trialFee H
    rw [g.ghost_union hz,g.group_price h1]

/-- The old history and initial prizes are fixed before the comparator
is specified. Each choice of F then receives one set of virtual links
and one exact fee integral, shared at all price levels. -/
theorem comparison_trial (hr : g.Roster P h S p) (hf : g.completes P F) :
    ∃ K Y, g.Groups P h S p (realIds V (P ∪ F)) K Y ∧
      let H := realIds V (P ∪ F) ∪ K
      g.ready P h p H ∧ g.realBill P H ≤ g.bill F ∧ g.trialFee h P p H = Y ∧
      Y ≤ g.volume h P := by
  obtain ⟨hz,hp⟩ := g.comparison_start hf
  obtain ⟨K,Y,hh⟩ := g.get_groups hr hz hp
  exact ⟨K,Y,hh,g.original_trial hh⟩

end
end R67.Net
