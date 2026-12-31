import BOne.CellSpec
import Word3.ColumnStored

/-! Archived columns use the already verified per-lane moment format.
The definition here specifies what each physical producer must write.
The lemma computed identifies it with the dense batched expression. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
namespace BOne.Bins
open Word3 Word3.Ram Word3.Carry Word3.Columns
variable {κ m a v p b off d n g : ℕ} [Fact p.Prime] (kit : BOne.Setup.Rig κ p m a) (x : Instance)

def capacity (p : ℕ) := 2*p^Size.order

def columnFor (v b off : ℕ) (q : Pattern d) : Value p (Dims.highRows p m (a*v)) (d+1) :=
  fun job c E =>
    localValue x b off (Labels.live x (BOne.Seed.tag kit x v b off q) c E) job

def retainedCells (v b off : ℕ) (q : Pattern d) : Word3.Columns.Cells x p (Dims.highRows p m (a*v)) :=
  fun j E => Labels.live x (BOne.Seed.tag kit x v b off q) (x.C j) E

theorem required_columnFor (q : Pattern d) (j : Fin x.c)
    (E : Rank.Dig p (Dims.highRows p m (a*v))) :
    tabulate (capacity p) (fun job => columnFor kit x v b off q job (x.C j) E) =
      Cell.required x d b off (capacity p) (retainedCells kit x v b off q j E) := rfl

def high (p m a n : ℕ) := Dims.highRows p m (a*Dims.outer p m a n)
def size (x : Instance) (p m a n : ℕ) := cellCount p (high p m a n) x.c

variable (n : ℕ) (q : Pattern (Dims.internal κ n))

def columns := columnFor kit x (Dims.outer p m a n) (Dims.base κ) (n^κ) q
def live := retainedCells kit x (Dims.outer p m a n) (Dims.base κ) (n^κ) q

theorem computed (R : Size.Engine p m (a*Dims.outer p m a n)) (he : Size.Exact R)
    (hn : Dims.cutoff κ p m a ≤ n) (hx : Admissible x n κ g) (j : Fin x.c)
    (E : Rank.Dig p (high p m a n)) (job : Word3.Columns.Job (Dims.internal κ n+1)) :
    Size.weighted R x (BOne.Seed.tag kit x (Dims.outer p m a n) (Dims.base κ) (n^κ) q)
      (p^Size.order) (x.C j) E (left x (Dims.base κ) (n^κ) job) (right x (Dims.base κ) (n^κ) job)
    = columns kit x n q job (x.C j) E :=
  (Dims.size_ok kit hn hx).weighted_eq he q j E _ _

theorem live_valid (hn : Dims.cutoff κ p m a ≤ n) (hx : Admissible x n κ g) :
    Valid x (Dims.base κ) (n^κ) p (high p m a n) (capacity p) q (live kit x n q) := by
  constructor
  · exact fun j E => Readback.sub x
      (BOne.Seed.tag kit x (Dims.outer p m a n) (Dims.base κ) (n^κ) q) (x.C j) (some (some E))
  · exact fun j E => (Dims.size_ok kit hn hx).support q j E

def Decoded (out : ℕ) (y : Store) :=
  ∀ (j : Fin x.c) (E : Rank.Dig p (high p m a n)),
    cellValue out (size x p m a n) (cellID j E) y =
      Readback.eval (Dims.base κ) (n^κ) (capacity p) (x.C j)
        (BOne.Seed.sheet kit x (Dims.outer p m a n) (Dims.base κ) (n^κ) j)
        (q,some (some E)) ∧
    (0 < y (out+cellID j E) ↔ Hits x (Dims.base κ) (n^κ) q j (live kit x n q j E))

theorem decoded_of_output {out : ℕ} {y : Store}
    (hn : Dims.cutoff κ p m a ≤ n) (hx : Admissible x n κ g)
    (h : Output y out x (Dims.base κ) (n^κ) q (live kit x n q)) :
    Decoded kit x n q out y := by
  intro j E
  have ok := Dims.size_ok kit hn hx
  have hr := Readback.eval_eq (Nat.zero_lt_of_lt ok.base) ok.prime
    (BOne.Seed.assembled_consistent kit x hn hx j) (q,some (some E))
  exact ⟨(h j E).1.trans hr.symm,(h j E).2⟩

end BOne.Bins
