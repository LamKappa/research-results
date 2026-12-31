import RP.SF165.App.Solve
import RP.SF165.Supply.TimeSearch

namespace R65.App
open R67

theorem allQueries : Cost.Queries := by
  intro I V E D _ _ _ _ _ _ _ _ _ m x g P h d s t hh hd hs ht hp
  exact Supply.Cost.test hh hd hs ht hp

theorem time (A : Rate.Atlas) (k : ℕ) : Bounded (paper (algorithm A k)) :=
  fast (Cost.fast A k allQueries)

/-- The implementation with this market is a single program on sparse input
words. Both mathematical comparison obligations remain explicitly visible. -/
theorem conclude {A : Rate.Atlas} {k : ℕ} (hs : Stops k) (hf : Funds A) :
    Correct (16563/10000) (paper (algorithm A k)) ∧
      Bounded (paper (algorithm A k)) :=
  ⟨proved Sale.M_pos (approved hs hf),time A k⟩

end R65.App
