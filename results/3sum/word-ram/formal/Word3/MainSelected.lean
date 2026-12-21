import Word3.MainAgreement

/-! The plan equality transports both projection state and flags. -/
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

theorem produced {x : Prepare.Data T w} {q : Mask x} {W : ℕ}
    (r : Setup.Selection.Result x q W s y) (coef : Stored x q s) :
    Product x q y := by
  have reg : (J x q).Regions (unit x) W := by
    unfold unit arena
    exact r.fit.regions (Setup.job_valid x q)
  refine ⟨⟨W,reg⟩,?_,?_,r.stored coef⟩
  · rw [selected_eq]; exact r.state
  · rw [selected_eq]; exact r.delivered.flags

end Word3.Main
