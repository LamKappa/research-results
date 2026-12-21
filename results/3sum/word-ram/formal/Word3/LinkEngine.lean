import Word3.LinkTransfer

/-! Public contract of a uniform dense emitter. Its caller passes a
common constant prefix K, allowing the same physical matrix and scratch
area to be reused by the correction program. -/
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

structure Engine (T : Routes.Kit κ p m k) (W U : ℕ) where
  need : ℕ
  min : 12 ≤ need
  degree : ℕ
  power : ℕ
  code : ℕ → Ram.Code
  run : ∀ {x : Stage T W U} {K : ℕ} {D : Device} {mem : Store},
    x.task.F=K → need ≤ K → K ≤ (x.J.n+2)^W →
    x.Ready mem → D.words ≤ D.limit →
    x.sh.base+K+x.dense.z^26604804 ≤ D.words →
    (x.J.n+2)^degree ≤ D.limit → Ram.Fits D.limit mem →
    Achieves D (code K) mem (Ram.charge x.J.n (x.dense.z^29369640) power)
      fun y => x.Kept mem y ∧ x.Written (x.sh.base+K) y

end Word3.Probe.Link.Launch
