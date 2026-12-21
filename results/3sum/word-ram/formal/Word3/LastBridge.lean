import Word3.PlainBridge

/-! The rank interface writes precisely the representative rows needed by
the column collector. No entry belonging to an unselected row is read. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3050
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 135000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
variable (x : Prepare.Data T w) (q : Mask x)

theorem job_corrected (site : ℕ) (s : Store) (t : terms x)
    (given : (J x q).returnedFixed (selected x q) site (left x q t) (right x q t) s) :
    Columns.Corrected x.inst (Columns.primary x.inst.C) (Columns.columns T x.inst x.n q) t site s := by
  exact plain_corrected T x.inst (Scale.outer m k x.n) x.n (Scale.base κ) κ w x.bits x.cells q
    site s t given

end Word3.Main
