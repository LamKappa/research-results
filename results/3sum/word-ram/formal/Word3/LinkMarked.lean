import Word3.LinkSwitch

/-! Run the common dense code and read its phase from the preserved
descriptor. The instantaneous test is included in the measured time. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

variable {U : ℕ}
variable {κ k : ℕ} {T : Routes.Kit κ p m k}
variable {x : Stage T W U} {D : Device} {mem out : Store} {K z : ℕ}
namespace Platform
variable (p₀ : Platform T W U)

structure Room (x : Stage T W U) (D : Device) (K : ℕ) : Prop where
  min : p₀.need ≤ K
  fence : x.task.F=K
  small : K ≤ (x.J.n+2)^W
  width : (x.J.n+2)^p₀.degree K ≤ D.limit
  fits : x.J.Fits D.words D.limit
  space : x.sh.base + K + x.dense.z^26604804 ≤ D.words

theorem step {phase : ℕ} (r : p₀.Room x D K)
    (live : x.Ready mem) (safe : Ram.Fits D.limit mem)
    (hp : phase ≤ 2) (flag : mem (Task.H+12)=phase) :
    ∃ u out td tm, Run D.input D.length D.words D.limit (p₀.dense.code K) mem u td ∧
      Run D.input D.length D.words D.limit mark u out tm ∧
      td ≤ Ram.charge x.J.n (x.dense.z^29369640) p₀.dense.power ∧ tm=33 ∧
      x.Kept mem out ∧ x.Written (x.sh.base+K) out ∧ (out 0=0 ↔ phase=2) := by
  have h := x.areas
  have fit := r.fits
  have width := fit.width
  have tmp := fit.space
  have ht : p₀.dense.degree ≤ p₀.degree K := by unfold degree;omega
  obtain ⟨u,t,run,c,frame,written⟩ :=
    p₀.dense.run r.fence (le_trans (le_max_left ..) r.min) r.small live width r.space
      ((raised (size_two _) ht).trans r.width) safe
  have hflag : u (Task.H+12)=phase :=
    (frame.1.2 _ (by unfold Rank.Deploy.Job.static Task.H;omega)).trans flag
  obtain ⟨y,op,flag',e⟩ := mark_run (D:=D) (by unfold Task.H;omega) width hp hflag
  refine ⟨u,y,t,33,run,op,c,rfl,⟨⟨?_,?_⟩,?_⟩,?_,flag'⟩
  · exact fun i hi he => (e _ (by omega)).trans (frame.1.1 i hi he)
  · exact fun i hi => (e _ (by unfold Job.static at hi;omega)).trans (frame.1.2 i hi)
  · exact fun i hi he => (e _ (by omega)).trans (frame.2 i hi he)
  · have hl : x.J.tmp ≤ x.sh.location := x.sh.lo
    have := x.sh.high
    intro a ha g f
    exact (e _ (by omega)).trans (written _ ha g f)

end Platform
end Word3.Probe.Link.Launch
