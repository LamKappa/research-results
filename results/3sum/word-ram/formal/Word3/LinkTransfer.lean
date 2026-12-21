import Word3.LinkPackage

/-! Transfer an installed full-prefix page to the common dense task
and the written matrix back to the correction program. The two modules
use the same site, high column code and primary row index. -/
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
namespace Page
variable {x : Page p m W U} {K : ℕ} {mem : Store}

structure FullSize (T : Routes.Kit κ p m k) (x : Page p m W U) : Prop where
  large : Scale.cutoff κ m k ≤ x.J.n
  blocks : x.task.a = k * DenseJob.depth m k x.J.n
  len : x.v ≤ tailRows p m x.task.a
  stride : x.J.h=x.task.h

def stage (x : Page p m W U) (T : Routes.Kit κ p m k) (fit : FullSize T x) : Stage T W U :=
  ⟨x.sh,fit.large,DenseJob.depth m k x.J.n,rfl,fit.blocks,
    x.task.h,x.task.l,x.v,plan T.block x,by rw [←fit.blocks],
    by rw [←fit.blocks],by rw [←fit.blocks];exact fit.len,
    by rw [←fit.blocks];exact fit.stride⟩

variable (fit : FullSize T x)

theorem Ready.stage (h : Ready T.block x mem) : (x.stage T fit).Ready mem := by
  refine ⟨h.fixed,h.offsets,h.labels,h.counts,?_,h.src,h.base,h.weights⟩
  have u := h.shift
  rw [fit.blocks] at u
  exact u

private theorem transfer {a : ℕ} (eq : x.task.a = a)
    {hh : x.task.h ≤ highRows p m a} {hl : x.task.l ≤ lowRows p m a}
    (s : Serial p b)
    (package : Pad.Package s
      (Pad.labels x.J.D (plan b x) hh hl) x.J.x x.fa x.fb (x.sh.base+K) x.sh.initial mem) :
    x.SeedAt s K mem := by
  subst a
  have e : Pad.labels x.J.D (plan b x) hh hl = (panel b x).L :=
    x.task.labels_eq b x.trial
  rw [e] at package
  obtain ⟨F,hs,hv,hm⟩ := package
  exact ⟨F,hs,hv,fun _ _ => hm _⟩

theorem seed_at (h : (x.stage T fit).Written (x.sh.base+K) mem) :
    x.SeedAt T.serial K mem :=
  transfer (x:=x) (K:=K) (hh:=(x.stage T fit).high) (hl:=(x.stage T fit).middle)
    fit.blocks T.serial (Stage.package h)

theorem caller_frame {n : Store} (h : (x.stage T fit).Kept mem n) : x.Kept mem n := h

end Page
end Word3.Probe.Link.Launch
