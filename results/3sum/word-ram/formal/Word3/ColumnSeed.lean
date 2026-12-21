import Word3.ColumnStored
import Word3.AllReads

/-!
Connect the final adjusted table of the signed dense algorithm to the
actual decoder program. Every required first-representative entry is
specified in terms of the two original grouped and digit-weighted inputs.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace Word3.Columns
open Word3.Ram Word3.Carry Probe.Axes Routes

variable {κ m a v p b off d n g : ℕ} [Fact p.Prime] (kit : Kit κ p m a) (x : Instance)

def capacity (p : ℕ) := 2*p^rankOrder

def columnFor (v b off : ℕ) (q : Pattern d) : Value p (highRows p m (a*v)) (d+1) :=
  fun job c E =>
    corrected kit.block (a*v) (retained kit.block (a*v) x b off q)
      (Seed.emit kit x v b off q) (left x b off job) (right x b off job)
      (c,highMap p m (a*v) E)

def retainedCells (v b off : ℕ) (q : Pattern d) : Cells x p (highRows p m (a*v)) :=
  fun j E => Labels.live x (Seed.tag kit x v b off q) (x.C j) E

theorem tabulate_columnFor (q : Pattern d) (j : Fin x.c)
    (E : Rank.Dig p (highRows p m (a*v))) :
    tabulate (capacity p) (fun job => columnFor kit x v b off q job (x.C j) E) =
      Seed.assembled kit x v b off q j E := rfl

theorem required_columnFor (q : Pattern d) (j : Fin x.c)
    (E : Rank.Dig p (highRows p m (a*v))) :
    tabulate (capacity p) (fun job => columnFor kit x v b off q job (x.C j) E) =
      Cell.required x d b off (capacity p) (retainedCells kit x v b off q j E) :=
  Seed.unmerged kit x v b off q j E

def high (p m a n : ℕ) := highRows p m (a*Scale.outer m a n)
def size (x : Instance) (p m a n : ℕ) := cellCount p (high p m a n) x.c

variable (n : ℕ) (q : Pattern (Scale.internal κ n))

def columns :=
  columnFor kit x (Scale.outer m a n) (Scale.base κ) (n^κ) q

def live :=
  retainedCells kit x (Scale.outer m a n) (Scale.base κ) (n^κ) q

theorem live_valid (hn : Scale.cutoff κ m a ≤ n) (hx : Admissible x n κ g) :
    Valid x (Scale.base κ) (n^κ) p (high p m a n) (capacity p) q (live kit x n q) := by
  constructor
  · exact fun j E => Readback.sub x
      (Seed.tag kit x (Scale.outer m a n) (Scale.base κ) (n^κ) q) (x.C j) (some (some E))
  · exact fun j E => (Seed.assembled_consistent kit x hn hx j).bound q E

def Decoded (out : ℕ) (y : Store) :=
  ∀ (j : Fin x.c) (E : Rank.Dig p (high p m a n)),
    cellValue out (size x p m a n) (cellID j E) y =
      Readback.eval (Scale.base κ) (n^κ) (capacity p) (x.C j)
        (Seed.sheet kit x (Scale.outer m a n) (Scale.base κ) (n^κ) j)
        (q,some (some E)) ∧
    (0 < y (out+cellID j E) ↔ Hits x (Scale.base κ) (n^κ) q j (live kit x n q j E))

theorem decoded_of_output {out : ℕ} {y : Store}
    (hn : Scale.cutoff κ m a ≤ n) (hx : Admissible x n κ g)
    (h : Output y out x (Scale.base κ) (n^κ) q (live kit x n q)) :
    Decoded kit x n q out y := by
  intro j E
  have ok := Scale.size_ok kit.cfg hn hx
  have hr := Readback.eval_eq (Nat.zero_lt_of_lt ok.base) ok.prime
    (Seed.assembled_consistent kit x hn hx j) (q,some (some E))
  exact ⟨(h j E).1.trans hr.symm,(h j E).2⟩

end Word3.Columns
