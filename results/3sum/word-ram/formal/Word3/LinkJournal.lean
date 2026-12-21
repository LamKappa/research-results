import Word3.LinkProbeUse

/-! The selector's score budget covers its actual initial event table
and every factor of eight allowed by the tail passes. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1700
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 480000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W U κ k : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

open Word3.Setup
variable {w : ℕ} (x : Prepare.Data T w) (q : Carry.Pattern (Scale.internal κ x.n))

theorem journal_valid : (journal x q).Valid :=
  report_valid _ _ _ _ _ x.grid.pbig

theorem journal_initial : (journal x q).total ≤ x.z^35595215 := by
  have pop := population x q
  have h := initial_bound T.block (candidate T.block x.copies) (job x q).D
    (split p m x.copies) rankOrder pop.valid pop.sizes (by decide)
    (x.grid.enough le_rfl pop.dimension)
  exact h.trans (initial_grid x.grid T.ready)

theorem journal_bound : 8^(job x q).t * (journal x q).total ≤ x.z^35595218 := by
  have h := times (x.grid.tail_eights (v:=(job x q).t) le_rfl) (journal_initial x q)
  rw [show (3:ℕ)+35595215=35595218 by decide] at h
  exact h

end Word3.Probe.Link.Launch

