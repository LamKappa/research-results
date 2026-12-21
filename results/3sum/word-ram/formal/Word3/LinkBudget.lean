import Word3.LinkDock
import Word3.LinkProbeRun
import Word3.LinkPrice

/-! The prefix, clock and word exponent come after W and the four
programs have been fixed. In particular the address bound used to
compile those programs never depends on their own scratch sizes. -/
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
    {D : Device} {mem source : Store} {j i : ℕ}

namespace Library
variable (L : Library T W)

def K := max L.calls.need L.leading
def M := max L.degree (L.calls.degree L.K)
def body := L.calls.invoke L.K
def duration (x : Prepare.Data T w) := L.calls.time x.n x.z
def exponent := max L.calls.clock (max (L.warm.exponent+191+1) (L.probe.exponent+191+1))

theorem start_time (x : Prepare.Data T w) :
    (L.init x).price 0 ≤ Ram.charge x.n (x.z^29369640) L.exponent :=
  Ram.charge.up (probe_charge (e:=L.warm.exponent) x.grid.pos)
    ((le_max_left ..).trans (le_max_right ..))

theorem check_time (x : Prepare.Data T w) :
    L.price x ≤ Ram.charge x.n (x.z^29369640) L.exponent :=
  Ram.charge.up (probe_charge (e:=L.probe.exponent) x.grid.pos)
    ((le_max_right ..).trans (le_max_right ..))

theorem emit_time (x : Prepare.Data T w) :
    L.duration x ≤ Ram.charge x.n (x.z^29369640) L.exponent :=
  Ram.charge.up (L.calls.time_le x.n x.grid.pos) (le_max_left ..)

structure Room (L : Library T W) (x : Prepare.Data T w)
    (q : Carry.Pattern (Scale.internal κ x.n)) (D : Device) : Prop where
  size : Size x q W
  fit : (job x q).Fits D.words D.limit
  small : L.K ≤ x.n
  width : (x.n+2)^L.M ≤ D.limit
  placed : (job x q).scratchEnd + reserve (job x q) L.K x.z ≤ D.words

namespace Room
variable {L} (r : L.Room x q D)
include r

theorem dock {a : ℕ} (ha : a ≤ (job x q).h) :
    Dock L.calls x q D L.K ((job x q).work a) :=
  ⟨r.size,r.fit,le_max_left ..,r.small,
   (raised (size_two _) (le_max_right ..)).trans r.width,
   (Nat.add_le_add_right (Job.work_le (job_valid x q) ha) _).trans r.placed⟩

theorem probes (stored : Stored x q source) :
    (job x q).Probes source D.input D.length D.words D.limit (journal x q)
      (L.init x) (L.check x) (L.price x) := by
  apply L.probes r.size r.fit stored _ ((raised (size_two _) (le_max_left ..)).trans r.width)
  have a : (job x q).tmp ≤ (job x q).scratchEnd := by
    unfold Job.scratchEnd
    omega
  have b : L.leading ≤ L.K := le_max_right ..
  have c : L.leading ≤ L.K+(job x q).x.c*p^(job x q).h :=
    b.trans (Nat.le_add_right ..)
  exact (Nat.add_le_add a (Nat.add_le_add_right c _)).trans r.placed

end Room
end Library
end Word3.Probe.Link.Launch

