import Word3.ColumnScale

/-!
Specialized physical terminal program on the large branch. Its execution
starts with the adjusted monomial outputs, and writes the exact two fields
of each live sheet cell at every original target position.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace Word3.Columns
open Word3.Ram Word3.Carry Routes

variable {κ p m a n g ptr col out s w : ℕ} [Fact p.Prime] {kit : Kit κ p m a}
    {x : Instance} {q : Pattern (Scale.internal κ n)}
    {rep : Fin x.c → Fin x.c} {r : Store}

def readProgram (κ p : ℕ) := program (Scale.base κ) p κ (capacity p)

def cost (κ p m a n U : ℕ) :=
  budget κ (high p m a n) (dim κ n) (capacity p) U
    (terminalTime n (Scale.base κ) (κ+2) (capacity p))

structure Loaded (kit : Kit κ p m a) (x : Instance) (n : ℕ)
    (q : Pattern (Scale.internal κ n)) (rep : Fin x.c → Fin x.c)
    (ptr col out : ℕ) (r : Store) : Prop where
  header : Header (Scale.internal κ n) (high p m a n) col out (carryWord q) r
  pointer : r 10 = (ptr : ℤ)
  reps : RepArray r ptr rep
  data : Stored x (capacity p) rep (columns kit x n q) col r

theorem read_run (hn : Scale.cutoff κ m a ≤ n) (hx : Admissible x n κ g)
    (hrep : Reps x rep) (hfit : Fits w r)
    (hs : Room s w (dim κ n) (capacity p) (size x p m a n) col out)
    (hr : RepRoom s (dim κ n) (capacity p) x.c ptr out (size x p m a n))
    (hw : minWord κ p m a g (capacity p) n ≤ w)
    (hload : Loaded kit x n q rep ptr col out r) :
    ∃ y t, Run (x.tape n) (inputWords n) s w (readProgram κ p) r y t ∧
      t ≤ cost κ p m a n (size x p m a n) ∧ Fits w y ∧ Decoded kit x n q out y ∧
      Untouched (dim κ n) (capacity p) (size x p m a n) out (size x p m a n) r y := by
  have ok := Scale.size_ok kit.cfg hn hx
  obtain ⟨hreg,hw'⟩ := register hs.short hw
  have hpresent : Present r col x (Scale.base κ) (n^κ) (Scale.internal κ n) (capacity p)
      rep (live kit x n q) :=
    hload.data.present hrep (required_columnFor kit x q)
  have hn' : 1 < n := (le_max_left _ _ : 2 ≤ Scale.cutoff κ m a).trans hn
  obtain ⟨y,t,h,ht,hf,ho,hg⟩ :=
    program_run hx ok.base ok.prime ok.big (Scale.digit_width κ hn') hs hreg hw' hr
      hload.reps hload.pointer hload.header hfit (live_valid kit x n q hn hx) hpresent
  exact ⟨y,t,h,ht,hf,decoded_of_output kit x n q hn hx ho,hg⟩

def need (κ p m a n N : ℕ) :=
  layout (dim κ n) (capacity p) N (cellCount p (high p m a n) N)

theorem tariff (cfg : Scale.Settings κ p m a) (g : ℕ) :
    ∃ time area width, ∀ n, Scale.cutoff κ m a ≤ n → ∀ x, Admissible x n κ g →
      cost κ p m a n (size x p m a n) ≤ (2*Scale.factor time)*z m a n^26604803 ∧
      need κ p m a n x.c ≤ (2*Scale.factor area)*z m a n^26604803 ∧
      minWord κ p m a g (capacity p) n ≤ (n+2)^width := by
  obtain ⟨time,h₁⟩ := clocks cfg (capacity p)
  obtain ⟨area,h₂⟩ := areas κ m a (capacity p)
  obtain ⟨width,h₃⟩ := words cfg g (capacity p)
  refine ⟨time,area,width,fun n hn x hx => ?_⟩
  have hpos : x.c ≤ size x p m a n :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (NeZero.pos p))
  exact ⟨(h₁ n hn _).trans (size_charge cfg hn hx time),
    (h₂ n hn _ _ hpos).trans (size_charge cfg hn hx area),h₃ _ hn⟩

end Word3.Columns
