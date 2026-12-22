import RP.SF167.LevelMoves
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {b' : V → ℚ} {t Y : ℚ} {N : Finset E}


structure Cleared (N M F : Finset E) (p d : V → ℚ) (Y : ℚ) : Prop where
  actual : F ⊆ N
  stable : g.Stable F p
  lower : g.rent F p + (g.bill F + g.bill (F ∩ M))/2 ≤ ∑ v, d v
  upper : ∀ C ⊆ N, (∑ v, d v) ≤ g.score C p + quoteSlack*Y

variable {scan : g.Scanner N} {m : ℕ}

theorem end_level (h : g.Descent N M p Y scan F T d m)
    (hy : 0 ≤ Y) (hpay : (∑ v, p v) = 2*Y) :
    g.Cleared N M T p d Y ∧ g.score T p ≤ g.score F p := by
  induction h with
  | @endAt F d hs hf hd hdecline =>
    have h' := scan.valid _ (less_nn (allowance V Y) d)
    rw [hdecline] at h'
    exact ⟨⟨hs,hf,g.prices_total hd,fun _ h =>
      g.closed_level h' h hy (g.prices_bound hd) hpay⟩,le_rfl⟩
  | bought _ _ _ _ _ _ he _ ih =>
    exact ⟨ih.1,ih.2.trans (by linarith only [he,allowance_nn V hy])⟩

/-- A new price level first prunes the previous graph and then makes at
most 200000000 n changes. -/
theorem from_previous (hy : 0 ≤ Y) (hn : ∀ v, 0 ≤ p v) (hpay : (∑ v, p v) = 2*Y)
    (hm : g.Marked M p) (scan : g.Scanner N) (hs : F ⊆ N) (hcap : g.score F p ≤ 2*Y) :
    ∃ T d, g.Cleared N M T p d Y ∧ g.score T p ≤ g.score F p ∧
      ∃ H ⊆ F, g.Stable H p ∧ g.score H p ≤ g.score F p ∧
        ∃ m ≤ rounds V, g.Descent N M p Y scan H T d m := by
  obtain ⟨H,hH,hf,hh⟩ := g.stabilize hn F
  have he := hh _ (Subset.refl _)
  obtain ⟨T,d,m,ht,hm'⟩ := g.descend hy hm scan (hH.trans hs) hf (rounds V)
    ((he.trans hcap).trans_eq (rounds_suffice p hpay).symm)
  obtain ⟨hc,h'⟩ := g.end_level ht hy hpay
  exact ⟨T,d,hc,h'.trans he,H,hH,hf,he,m,hm',ht⟩

end
end R67.Net
