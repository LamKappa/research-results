import Word3.LinkDock

/-! Empty and partial high or middle plans use the same compiled emitter.
The unavailable high columns are padding. Only the required cells reappear
in the statement. The stride is always the complete high-table width. -/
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
variable {w : ℕ} {x : Prepare.Data T w} {q : Carry.Pattern (Scale.internal κ x.n)}
    {D : Device} {mem source : Store} {K j i : ℕ}

namespace Dock
variable {A : Platform T W U} {base loc v h l phase : ℕ} {f g : ℤ → ℤ}

variable (r : Dock A x q D K base)

def before (band : Band (job x q) W U loc base f g)
    (P : Rank.Plan p (job x q).dim h (l+0))
    (hh : h ≤ (job x q).h) (hl : l ≤ (job x q).l) : Stage T W U :=
  ⟨r.sheet band (Nat.zero_le _) (job x q).first_in, x.large, DenseJob.depth m k x.n,
    rfl,rfl,h,l,0,P,hh,hl,Nat.zero_le _,rfl⟩

include r in
theorem early {P : Rank.Plan p (job x q).dim h (l+0)}
    (band : Band (job x q) W U loc base f g)
    (hh : h ≤ (job x q).h) (hl : l ≤ (job x q).l) (hp : phase < 2)
    (loaded : Loaded (job x q) l 0 P phase loc base f g mem)
    (stored : Stored x q mem) (safe : Ram.Fits D.limit mem) :
    (job x q).emitFixed D.input D.length D.words D.limit (A.invoke K)
      (A.time x.n x.z) K base P f g mem := by
  let s := r.before band P hh hl
  have enough : A.Room s D K := ⟨r.min,rfl,r.prefix_short,r.width,r.fit,r.at_stage s rfl rfl⟩
  have ready : s.Ready mem :=
    ⟨loaded.fixed,loaded.offsets,loaded.labels,loaded.counts,stored,loaded.src,loaded.pos,loaded.values⟩
  obtain ⟨u,t,run,cost,answer,keep⟩ := A.early enough ready safe hp loaded.mode rfl
  exact ⟨u,t,run,cost,answer,keep⟩

end Dock
end Word3.Probe.Link.Launch


