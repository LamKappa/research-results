import Word3.MainAgreement

/-! The terminal emitter uses this same final selection. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1300
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
open Probe.Link.Launch
variable {j : Turn T w N K}

theorem plan_view (x : Prepare.Data T w) (q : Mask x) :
    Terminal.plan x q = Terminal.planAt x q (Setup.job x q).t := rfl

def finalAt (x : Prepare.Data T w) (q : Mask x) (v : ℕ) :=
  let L := Setup.job x q
  L.D.finish rankOrder L.h L.l (journal x q) v

theorem at_eq (x : Prepare.Data T w) (q : Mask x) (v : ℕ) :
    Terminal.planAt x q v = (finalAt x q v).1 := rfl

theorem at_final (x : Prepare.Data T w) (q : Mask x) :
    (finalAt x q (Setup.job x q).t).1 = (Setup.Selection.final x q).1 := rfl

theorem same_plan (x : Prepare.Data T w) (q : Mask x) :
    selected x q = Terminal.plan x q :=
  (selected_eq x q).trans (((plan_view x q).trans
    (at_eq x q (Setup.job x q).t)).trans (at_final x q)).symm

end Word3.Main
