import Word3.ColumnTour
import BOne.ColFinish

/- Adapted from Word3/ColumnBatch.lean, W1. B1 parameter and address specialization. -/

/-!
One batch is associated with a single carry. Its arrays are addressed
by global pointers; the high-label block is reused for each carry.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace BOne.Bins
open Word3
open Word3.Columns hiding pick fast_left fast_right capacity columnFor retainedCells required_columnFor high size columns live live_valid Decoded decoded_of_output Large dim z digit_small p_high high_small size_power size_charge clocks areas minWord words register readProgram cost Loaded read_run need tariff
open Word3.Ram

variable {X : Type} {C : Context X} {κ p m a g : ℕ} [Fact p.Prime] {kit : BOne.Setup.Rig κ p m a}

structure Batch (C : Context X) (kit : BOne.Setup.Rig κ p m a) (g : ℕ) where
  inst : X → Instance
  q : (x : X) → Carry.Pattern (BOne.Dims.internal κ (C.n x))
  rep : (x : X) → Fin (inst x).c → Fin (inst x).c
  base : X → ℕ
  ptr : X → ℕ
  col : X → ℕ
  out : X → ℕ
  saved : X → ℕ → Prop
  raw : Raw C inst κ g
  large : ∀ x, BOne.Dims.cutoff κ p m a ≤ C.n x
  repOk : ∀ x, Reps (inst x) (rep x)
  baseFast : NatFast C base
  ptrFast : NatFast C ptr
  colFast : NatFast C col
  outFast : NatFast C out
  carryFast : NatFast C (fun x => carryWord (q x))
  ready : ∀ {x D y}, C.ready x D y → C.fence x ≤ base x ∧
    Placement D.words (base x) (dim κ (C.n x)) (capacity p) (inst x).c
      (size (inst x) p m a (C.n x)) (ptr x) (col x) (out x) ∧ RepArray y (ptr x) (rep x)
  free : ∀ {x D r u}, C.ready x D r →
    Keep r u (base x+9) (base x+9+6) → C.ready x D u

def num (κ p n : ℕ) := (schedule (dim κ n) (capacity p)).length

namespace Batch
variable (A : Batch C kit g)
def width (x : X) := size (A.inst x) p m a (C.n x)

def value (x : X) := columns kit (A.inst x) (C.n x) (A.q x)

def jobs (C : Context X) (κ p : ℕ) := fun x => num κ p (C.n x)

abbrev Ord (C : Context X) (κ p : ℕ) := Tour.Index (jobs C κ p)

def job (j : Ord C κ p) := pick κ (capacity p) (C.n j.1.1) j.1.2

def producer : Producer C (jobs C κ p) A.width A.col where
  spec x i := Corrected (A.inst x) (A.rep x) (A.value x)
    (pick κ (capacity p) (C.n x) i) (A.col x + i.val*A.width x)
  saved := A.saved
  above := by
    intro x D r h
    obtain ⟨lo,hv,_⟩ := A.ready h
    exact lo.trans ((Nat.le_add_right _ _).trans hv.col_start)
  nearby := by
    intro x i y z h hf j hj E
    exact (hf _ (cellID_lt j E)).trans (h j hj E)

def stage := A.producer.tour.stage

theorem inside : Embeds A.stage C (fun j => j.1.1) := A.producer.inside

include A in
theorem numFast : NatFast C (jobs C κ p) :=
  count_fast (A.raw.insideBOne.read.add (NatFast.const C 1)) _

include A in
theorem numTiny : Tiny C.n (jobs C κ p) := by
  have h := requests_tiny (A.raw.insideBOne.add (Width.const C 1)).short.tiny (capacity p)
  exact h.of_le (fun _ => (schedule_length _ _).le)

theorem widthFast : NatFast C A.width := size_fast kit.cfg A.raw

theorem indexFast : NatFast A.stage (fun j => j.1.2.val) :=
  A.producer.tour.index A.numFast.word

def site (j : Ord C κ p) := A.col j.1.1 + j.1.2.val * A.width j.1.1

theorem siteFast : NatFast A.stage A.site :=
  (A.inside.nat A.colFast).add (A.indexFast.mul (A.inside.nat A.widthFast))

theorem stageRaw : Raw A.stage (fun j => A.inst j.1.1) κ g := A.raw.pull A.inside

theorem finish {x : X} {D : Device} {r y : Store} (h : A.producer.Complete x D r y) :
    Stored (A.inst x) (capacity p) (A.rep x) (A.value x) (A.col x) y :=
  fun t ht => h.2.2 ⟨t,ht⟩

end Batch
end BOne.Bins
