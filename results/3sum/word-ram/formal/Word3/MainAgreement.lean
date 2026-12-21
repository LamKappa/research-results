import Word3.MainJoin

/-! The deterministic plan reached by selection is the one used by
the labelled cells and the final invocation. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1200
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 90000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
open Probe.Link.Launch
variable {j : Turn T w N K}

theorem view_choice (x : Prepare.Data T w) (q : Mask x) :
    selected x q =
    choice T x.inst (Scale.outer m k x.n) x.n (Scale.base κ) κ w x.bits x.cells q := rfl

theorem view_picked (x : Prepare.Data T w) (q : Mask x) :
    (picked T x.inst (Scale.outer m k x.n) x.n (Scale.base κ) κ w x.bits x.cells q).1 =
    (Setup.Selection.final x q).1 := rfl


theorem selected_eq (x : Prepare.Data T w) (q : Mask x) :
    selected x q = (Setup.Selection.final x q).1 :=
  ((view_choice x q).trans
    (joined T x.inst (Scale.outer m k x.n) x.n (Scale.base κ) κ w x.bits x.cells q)).trans
    (view_picked x q)

end Word3.Main
