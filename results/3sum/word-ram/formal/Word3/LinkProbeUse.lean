import Word3.LinkSystem

/-! Both calls expected by the rank driver, with exactly its scan
state, old score and tested menu-row score. The initial computation
does not require a pre-existing return table. -/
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

open Rank.Deploy Word3.Setup
variable {w : ℕ} {x : Prepare.Data T w} {q : Carry.Pattern (Scale.internal κ x.n)}
    {D : Device} {mem source : Store} {K j i : ℕ}

theorem Size.tmp (h : Size x q W) : (job x q).tmp ≤ (x.n+2)^W := by
  have := h.address
  have := (job x q).bounds 0
  omega

def Stored (x : Prepare.Data T w) (q : Carry.Pattern (Scale.internal κ x.n)) (m : Store) :=
  Schedule.Stored m (job x q).M (candidate T.block x.copies)

theorem Stored.move (h : Stored x q source) (e : (job x q).unchanged source mem) :
    Stored x q mem := by
  intro i j
  have high := Nat.mul_le_mul_right x.bits i.isLt
  rw [Nat.succ_mul] at high
  have hi : j.val < x.bits := j.isLt
  have hz : (job x q).B = (job x q).M + x.copies*x.bits := rfl
  change mem ((job x q).M + i.val*x.bits+j.val) = _
  exact (e _ (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))).trans (h i j)

def probeLimit (K z : ℕ) := K+z^26604804

theorem population (x : Prepare.Data T w) (q : Carry.Pattern (Scale.internal κ x.n)) :
    Axes.Input (job x q).D x.z := by
  dsimp only [Job.D,job,Job.dim,Prepare.Data.z]
  exact signed_input T.cfg x.large x.ok q

def report0 (b : Orbit.Fixed p (25*m)) (J : Job p rankOrder) :=
  startEvents b (candidate b J.blocks) J.D (split p m J.blocks) rankOrder

def journal (x : Prepare.Data T w) (q : Carry.Pattern (Scale.internal κ x.n)) :=
  report0 T.block (job x q)

theorem probe_ready {next : Bool} (g : Task.Engine T.block W next T.ready)
    (size : Size x q W) (fit : (job x q).Fits D.words D.limit)
    (saved : Stored x q source)
    (space : (job x q).tmp + probeLimit g.K x.z ≤ D.words)
    (word : (x.n+2)^Task.word g ≤ D.limit)
    (duration : (if next then i+1 else i) ≤ (job x q).t)
    (e : (job x q).unchanged source mem)
    (state : (job x q).State (job x q).l i (trace T.block (job x q) i).1 mem)
    (index : mem 6=j) (row : j < (job x q).H)
    (safe : Ram.Fits D.limit mem) :
    (job x q).score D.input D.length D.words D.limit (Task.evaluation g x.n x.z)
      j (value T.block (job x q) i j next) mem := by
  have h := gate (J:=job x q) (v:=i) (j:=j) (I:=D.input) (r:=D.length)
    (mem:=mem) (z:=x.z) (s:=D.words) (w:=D.limit) g (job_valid x q) fit x.grid
    (population x q) size.blocks size.tmp rfl duration space word
    (saved.move e) state index row safe
  exact h

namespace Library

variable (L : Library T W)
def init (x : Prepare.Data T w) := Task.evaluation L.warm x.n x.z
def check (x : Prepare.Data T w) := Task.evaluation L.probe x.n x.z
def price (x : Prepare.Data T w) := Task.ticks x.n x.z L.probe.exponent
def leading := max L.warm.K L.probe.K
def degree := max (Task.word L.warm) (Task.word L.probe)

end Library
end Word3.Probe.Link.Launch
