import RP.SF165.App.Operational
import RP.SF165.Stop.Complete
import RP.SF165.Ledger.Budgeted

namespace R65.App
noncomputable section
open R67 R67.Net

/- The same fixed bit algorithm for all instances. -/
def span : ℕ := Classical.choose (Band.enough_exists Band.shifts)

theorem span_ok : Band.Enough Band.shifts span :=
  Classical.choose_spec (Band.enough_exists Band.shifts)

theorem stopped : Stops span := by
  intro V E D _ _ _ _ _ _ _ _ _ _ _ g P F h hz hn hh hf Y T K b hs ha
  exact Stop.complete span_ok g P F h hz hn hh hf Y T K b hs ha

def execute (A : Rate.Atlas) := paper (algorithm A span)

theorem remaining (A : Rate.Atlas) (h : Ledger.Earns) :
    Correct (16563/10000) (execute A) ∧ Bounded (execute A) :=
  conclude stopped (Ledger.pays_all h A)

theorem reduce (A : Rate.Atlas) (h : Ledger.Earns) : Target :=
  reduced stopped (Ledger.pays_all h A) (Cost.fast A span allQueries)

end
end R65.App
