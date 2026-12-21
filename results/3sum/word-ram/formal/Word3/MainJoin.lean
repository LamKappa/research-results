import Word3.MainSelector
import Word3.PlainBridge

/-! Identify the actual journal used by selection at an arbitrary
grid depth. All data are uninstantiated at this comparison. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 250000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
open Probe.Link.Launch
variable (T : Routes.Kit κ p m k) (u : Instance) (v n b a w ell size : ℕ)
    {d : ℕ} (q : Pattern d)

def picked :=
  let L := plain p m k u v n b a w ell size q
  L.D.finish rankOrder L.h L.l (report0 T.block L) L.t

theorem joined :
    choice T u v n b a w ell size q = (picked T u v n b a w ell size q).1 := by
  simp only [choice,picked,id_eq,Last.plan,Rank.selectedPlan,Job.D,report0,reports,plain]
  rfl

end Word3.Main
