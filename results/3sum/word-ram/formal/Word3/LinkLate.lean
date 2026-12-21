import Word3.LinkDock

/-! Arbitrary bounded signed weights on a full high and middle prefix.
The same invocation also accepts a tested tail candidate. It uses the
second-gate premise only on that candidate. -/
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

def page (band : Band (job x q) W U loc base f g)
    (hv : v ≤ (job x q).t) (hj : j < (job x q).H) (next : Bool) : Page p m W U :=
  ⟨r.sheet band hv hj,next⟩

theorem late {next : Bool} (band : Band (job x q) W U loc base f g)
    (hv : v ≤ (job x q).t) (hj : j < (job x q).H)
    (length : (if next then v+1 else v) ≤ (job x q).t)
    (passed : (r.sheet band hv hj).passed T.block next)
    (loaded : Loaded (job x q) (job x q).l (if next then v+1 else v)
      (Page.plan T.block (r.page band hv hj next)) 2 loc base f g mem)
    (stored : Stored x q mem) (safe : Ram.Fits D.limit mem) :
    (job x q).emitFixed D.input D.length D.words D.limit (A.invoke K)
      (A.time x.n x.z) K base (Page.plan T.block (r.page band hv hj next)) f g mem := by
  let y := r.page band hv hj next
  have dims : Page.FullSize T y := ⟨x.large,rfl,length,rfl⟩
  have a : A.Room (y.stage T dims) D K := ⟨r.min,rfl,r.prefix_short,r.width,r.fit,r.at_stage (y.stage T dims) rfl rfl⟩
  have ready : Page.Ready T.block y mem :=
    ⟨loaded.fixed,loaded.offsets,loaded.labels,loaded.counts,stored,loaded.src,loaded.pos,loaded.values⟩
  have cr : y.Room A.correction K x.z D :=
    ⟨(le_max_right ..).trans r.min,rfl,x.grid,population x q,x.fitted.large,length,
      passed,r.space,r.correction_word,r.fit,rfl⟩
  obtain ⟨out,t,run,cost,answer,keep,_⟩ := A.late dims a ready safe loaded.mode cr
  exact ⟨out,t,run,cost,answer,keep⟩

end Dock
end Word3.Probe.Link.Launch


