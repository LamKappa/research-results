import Word3.MainKeep
import Word3.LinkLoaded

/-! The actual trial selector and the last weighted call meet on an
unchanged parameter table, selected labels and deletion bits. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
open Probe.Link.Launch

abbrev Mask (x : Prepare.Data T w) := Pattern (Scale.internal κ x.n)
variable (x : Prepare.Data T w) (q : Mask x)
abbrev J := Setup.job x q

def selected : (J x q).Final := by
  simp only [Job.Final,Job.dim,J,Setup.job]
  exact Last.plan T x.inst (Scale.outer m k x.n) (Scale.base κ) (x.n^κ) q

abbrev terms := Columns.Job (Scale.internal κ x.n+1)

def left (t : terms x) :=
  Last.fA T x.inst (Scale.outer m k x.n) (Scale.base κ) (x.n^κ) q t
def right (t : terms x) :=
  Last.fB T x.inst (Scale.outer m k x.n) (Scale.base κ) (x.n^κ) q t

def U (κ p w : ℕ) := Columns.sourceDegree (Scale.base κ) w (Columns.capacity p)

structure Fixed (x : Prepare.Data T w) (q : Mask x) (s : Store) : Prop where
  state : (J x q).State (J x q).l (J x q).t (selected x q) s
  marked : (J x q).Marked (selected x q) s
  shifts : Stored x q s

theorem Fixed.move {x : Prepare.Data T w} {q : Mask x} {b W : ℕ}
    (h : Fixed x q s) (r : (J x q).Regions b W)
    (eq : ∀ i, needed (J x q) i → y i = s i) : Fixed x q y :=
  ⟨state_move h.state (Setup.job_valid x q) r eq,flags_move h.marked r eq,
    h.shifts.move (fun i hi => eq i (input_slot r hi))⟩

theorem Fixed.lower {x : Prepare.Data T w} {q : Mask x} {W : ℕ}
    (h : Fixed x q s) (r : (J x q).Regions (unit x) W)
    (eq : ∀ i < unit x, y i=s i) : Fixed x q y :=
  h.move r fun i hi => eq i ((in_range r hi).trans_le r.boundary)

theorem Fixed.intact {x : Prepare.Data T w} {q : Mask x} {b W : ℕ}
    (h : Fixed x q s) (r : (J x q).Regions b W)
    (keep : (J x q).intact s y) : Fixed x q y :=
  h.move r fun i hi => keep.2 i hi.1

def header1 := header rankOrder+12
def header2 := header rankOrder+33
def header3 := header rankOrder+34

structure Params (x : Prepare.Data T w) (s : Store) : Prop where
  phase : s header1 = 2
  loc : s header2 = unit x
  target : s header3 = launch x

theorem params_small {W : ℕ} (r : (J x q).Regions (unit x) W) :
    header1 < header2 ∧ header2 < header3 ∧ header3 < unit x := by
  have h := r.order
  unfold header1 header2 header3;omega

end Word3.Main
