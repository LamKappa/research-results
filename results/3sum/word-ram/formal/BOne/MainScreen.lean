import BOne.MainKeep
import BOne.LastValue

/- Adapted from Word3/MainScreen.lean in W1 for the B1 integer design. -/

/-! The actual trial selector and the last weighted call meet on an
unchanged parameter table, selected labels and deletion bits. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}

abbrev Mask (x : BOne.Setup.Data T w) := Pattern (BOne.Dims.internal κ x.n)
variable (x : BOne.Setup.Data T w) (q : Mask x)
abbrev J := Setup.job x q

def selected : (J x q).Final := (x.turn q).final

abbrev terms := Columns.Job (BOne.Dims.internal κ x.n+1)

def left (t : terms x) :=
  Last.firstWeight x.inst (J x q).D (selected x q) (Columns.left x.inst (Dims.base κ) (x.n^κ) t)
def right (t : terms x) :=
  Last.secondWeight x.inst (J x q).D (selected x q) (Columns.right x.inst (Dims.base κ) (x.n^κ) t)

def U (κ p w : ℕ) := Bins.sourceDegree (BOne.Dims.base κ) w (Bins.capacity p)

structure Fixed (x : BOne.Setup.Data T w) (q : Mask x) (s : Store) : Prop where
  state : (J x q).State (J x q).l (J x q).t (selected x q) s
  marked : (J x q).Marked (selected x q) s

theorem Fixed.move {x : BOne.Setup.Data T w} {q : Mask x} {b W : ℕ}
    (h : Fixed x q s) (r : (J x q).Regions b W)
    (eq : ∀ i, needed (J x q) i → y i = s i) : Fixed x q y :=
  ⟨state_move h.state (Setup.job_valid x q) r eq,flags_move h.marked r eq⟩

theorem Fixed.lower {x : BOne.Setup.Data T w} {q : Mask x} {W : ℕ}
    (h : Fixed x q s) (r : (J x q).Regions (unit x) W)
    (eq : ∀ i < unit x, y i=s i) : Fixed x q y :=
  h.move r fun i hi => eq i ((in_range r hi).trans_le r.boundary)

theorem Fixed.intact {x : BOne.Setup.Data T w} {q : Mask x} {b W : ℕ}
    (h : Fixed x q s) (r : (J x q).Regions b W)
    (keep : (J x q).intact s y) : Fixed x q y :=
  h.move r fun i hi => keep.2 i hi.1

def header1 := header BOne.Size.order+12
def header2 := header BOne.Size.order+33
def header3 := header BOne.Size.order+34

structure Params (x : BOne.Setup.Data T w) (s : Store) : Prop where
  phase : s header1 = 2
  loc : s header2 = unit x
  target : s header3 = launch x

theorem params_small {W : ℕ} (r : (J x q).Regions (unit x) W) :
    header1 < header2 ∧ header2 < header3 ∧ header3 < unit x := by
  have h := r.order
  unfold header1 header2 header3;omega

end BOne.Main
