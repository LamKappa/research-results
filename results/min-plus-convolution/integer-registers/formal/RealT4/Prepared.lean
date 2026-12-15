import RealT4.Readback

namespace RealT4
open RealT4.Machine
open RealT4.AP

/-- A1. Prepared group only. The hypotheses are attached to raw lists and the
numeric dimensions, before computation. The postcondition is the entire matrix
of answers in query order and bucket order. -/
theorem prepared_group {M h A D K b W : ℕ} {X : List Left} {Y : List Right}
    {Q : List Query} (s : Ready M h A D K b W X Y Q) {δ : ℝ} (hδ : 0 < δ)
    (hK : K ≤ M) :
    Runs M groupP (instanceIn h (b+1) A D K δ Q Y X) (getAll K X Y Q)
      (2000*((2*A*D*K)+Q.length+K*Q.length+Y.length+X.length+1)*(h+b+2)) ∧
    Machine.run groupP (instanceIn h (b+1) A D K δ Q Y X) = getAll K X Y Q := by
  have hr := s.group_runs hδ hK
  exact ⟨hr.relax (allCost_linear _ _ _ _ _ _ _),hr.exact⟩

end RealT4
