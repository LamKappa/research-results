import Steiner.Stack

/-!
# A conventional four-tape model

Each tape is bi-infinite, with alphabet blank, zero, one. Its finite
contents are stored relative to the head. Neither integer offsets nor
list indices occur in the tape operations. The offset theorem below
certifies the ordinary write-and-move semantics on every cell.
-/

namespace KSum.BT.One.Turing

abbrev Symbol := Option Bool

inductive Dir where
  | left | stay | right
  deriving DecidableEq, Repr

def Dir.offset : Dir → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- Nearest cells come first. The right half begins at the head. Beyond
either list, cells are blank. -/
structure Tape where
  left : List Symbol
  right : List Symbol
  deriving DecidableEq, Repr

namespace Tape

def add (s : Symbol) (xs : List Symbol) :=
  match s, xs with
  | none, [] => []
  | b, t => b :: t

def scan (t : Tape) : Symbol := t.right.headD none

def shift (t : Tape) (w : Symbol) : Dir → Tape
  | .left => ⟨t.left.tail, add (t.left.headD none) (add w t.right.tail)⟩
  | .stay => ⟨t.left, add w t.right.tail⟩
  | .right => ⟨add w t.left, t.right.tail⟩

def observe (xs : List Symbol) (n : ℕ) : Symbol := xs[n]?.getD none

def cell (t : Tape) : ℤ → Symbol
  | .ofNat n => observe t.right n
  | .negSucc n => observe t.left n

@[simp] theorem observe_zero (xs : List Symbol) : observe xs 0 = xs.headD none := by
  cases xs <;> rfl

@[simp] theorem observe_add (b : Symbol) (xs : List Symbol) : observe (add b xs) 0 = b := by
  cases b <;> cases xs <;> rfl

@[simp] theorem observe_add_next (b : Symbol) (xs : List Symbol) (i : ℕ) :
    observe (add b xs) (i+1) = observe xs i := by
  cases b <;> cases xs <;> simp [add, observe]

@[simp] theorem observe_tail (xs : List Symbol) (i : ℕ) :
    observe xs.tail i = observe xs (i+1) := by
  cases xs <;> simp [observe]

theorem scanned (t : Tape) : t.scan = t.cell 0 := by
  change t.right.headD none = observe t.right 0
  rw [observe_zero]
private theorem ofNatCast (n : ℕ) : Int.ofNat n = (n : ℤ) := rfl

/-- Write precisely the symbol at offset zero before moving by at
most one position. All other physical cells retain their symbols. -/
theorem local_shift (t : Tape) (w : Symbol) (d : Dir) (j : ℤ) :
    (t.shift w d).cell j =
      if j + d.offset = 0 then w else t.cell (j + d.offset) := by
  cases d with
  | stay =>
    rw [Dir.offset, add_zero]
    cases j with
    | ofNat n =>
      cases n with
      | zero => exact observe_add w _
      | succ k =>
        rw [ite_eq_right (by simp only [ofNatCast]; omega), shift, cell, cell, observe_add_next, observe_tail]
    | negSucc k => rw [ite_eq_right (by omega)]; rfl
  | right =>
    rw [Dir.offset]
    cases j with
    | ofNat n =>
      rw [ite_eq_right (by simp only [ofNatCast]; omega), show Int.ofNat n + 1 = Int.ofNat (n+1) by simp only [ofNatCast]; omega]
      exact observe_tail _ _
    | negSucc k =>
      cases k with
      | zero => exact observe_add w _
      | succ m =>
        rw [ite_eq_right (by omega), show Int.negSucc (m+1) + 1 = Int.negSucc m by omega]
        exact observe_add_next _ _ _
  | left =>
    rw [Dir.offset]
    cases j with
    | negSucc k =>
      rw [ite_eq_right (by omega), show Int.negSucc k + -1 = Int.negSucc (k+1) by omega]
      exact observe_tail _ _
    | ofNat n =>
      cases n with
      | zero =>
        rw [ite_eq_right (by simp only [ofNatCast]; omega), show Int.ofNat 0 + -1 = Int.negSucc 0 by simp only [ofNatCast]; omega]
        rw [shift, cell, cell, observe_add, observe_zero]
      | succ m =>
        cases m with
        | zero =>
          rw [ite_eq_left (by simp only [ofNatCast]; omega), shift, cell, observe_add_next, observe_add]
        | succ k =>
          rw [ite_eq_right (by simp only [ofNatCast]; omega),
            show Int.ofNat (k+1+1) + -1 = Int.ofNat (k+1) by simp only [ofNatCast]; omega]
          rw [shift, cell, cell, observe_add_next, observe_add_next, observe_tail]

def word (w : W) : Tape := ⟨[], w.map some⟩

@[simp] theorem scan_word (w : W) : (word w).scan = w.head? := by cases w <;> rfl

theorem unchanged (w : W) : (word w).shift (word w).scan .stay = word w := by
  cases w <;> rfl

theorem pop (w : W) : (word w).shift none .right = word w.tail := by
  cases w <;> rfl

theorem push (w : W) (b : Bool) :
    ((word w).shift (word w).scan .left).shift (some b) .stay = word (b :: w) := by
  cases w <;> rfl

end Tape

structure Tapes where
  main : Tape
  tmp : Tape
  aux : Tape
  saved : Tape
  deriving DecidableEq, Repr

namespace Tapes

def get (t : Tapes) : Reg → Tape
  | .main => t.main
  | .tmp => t.tmp
  | .aux => t.aux
  | .saved => t.saved

def change (t : Tapes) (r : Reg) (w : Symbol) (d : Dir) : Tapes :=
  match r with
  | .main => {t with main := t.main.shift w d}
  | .tmp => {t with tmp := t.tmp.shift w d}
  | .aux => {t with aux := t.aux.shift w d}
  | .saved => {t with saved := t.saved.shift w d}

theorem same (t : Tapes) (r : Reg) (w : Symbol) (d : Dir) :
    (t.change r w d).get r = (t.get r).shift w d := by cases r <;> rfl

theorem other (t : Tapes) {r s : Reg} (h : s ≠ r) (w : Symbol) (d : Dir) :
    (t.change r w d).get s = t.get s := by
  cases r <;> cases s <;> first | rfl | contradiction

def encode (s : Store) : Tapes :=
  ⟨Tape.word s.main, Tape.word s.tmp, Tape.word s.aux, Tape.word s.saved⟩

def isolated (x : W) : Tapes := ⟨Tape.word x, Tape.word [], Tape.word [], Tape.word []⟩

theorem read (s : Store) (r : Reg) : (encode s).get r = Tape.word (s.word r) := by
  cases r <;> rfl

theorem keep (s : Store) (r : Reg) :
    (encode s).change r ((encode s).get r).scan .stay = encode s := by
  cases r <;> simp only [encode, change, get, Tape.unchanged]

theorem pop (s : Store) (r : Reg) :
    (encode s).change r none .right = encode (s.pop r) := by
  cases r <;> simp only [encode, change, Tape.pop, Store.pop]

theorem push (s : Store) (r : Reg) (b : Bool) :
    ((encode s).change r ((encode s).get r).scan .left).change r (some b) .stay =
      encode (s.push r b) := by
  cases r <;> simp only [encode, change, get, Tape.push, Store.push]

end Tapes

structure Action (Q : Type) where
  dst : Q
  write : Symbol
  dir : Dir
  deriving DecidableEq, Repr

/-- Each control state selects one head in advance. Its static row
has three entries for the three possible symbols at that head. -/
structure Rule (Q : Type) where
  tape : Reg
  blank : Option (Action Q)
  zero : Option (Action Q)
  one : Option (Action Q)
  deriving DecidableEq, Repr

namespace Rule
variable {Q : Type}

def select (r : Rule Q) : Symbol → Option (Action Q)
  | none => r.blank
  | some false => r.zero
  | some true => r.one

def run (r : Rule Q) (t : Tapes) : Option (Q × Tapes) :=
  (r.select (t.get r.tape).scan).map fun a =>
    (a.dst, t.change r.tape a.write a.dir)

/-- Tabulation is used only by the compiler. The machine stores the
three resulting actions literally and has no functional operand. -/
def table (r : Reg) (f : Symbol → Option (Action Q)) : Rule Q :=
  ⟨r, f none, f (some false), f (some true)⟩

theorem table_select (r : Reg) (f : Symbol → Option (Action Q)) (s : Symbol) :
    (table r f).select s = f s := by
  rcases s with _ | (_ | _) <;> rfl

theorem table_run (r : Reg) (f : Symbol → Option (Action Q)) (t : Tapes) :
    (table r f).run t = (f (t.get r).scan).map (fun a =>
      (a.dst, t.change r a.write a.dir)) := by
  rw [run, table_select]
  rfl

end Rule

abbrev Control (n : ℕ) := Fin n × Bool

structure Machine where
  count : ℕ
  entry : Control count
  rows : List (Rule (Control count) × Rule (Control count))
  full : rows.length = count

namespace Machine

abbrev State (m : Machine) := Control m.count × Tapes

def fetch (m : Machine) (q : Control m.count) : Rule (Control m.count) :=
  let pair := m.rows[q.1.val]'(m.full.symm ▸ q.1.isLt)
  if q.2 then pair.2 else pair.1

def next (m : Machine) (s : m.State) := (m.fetch s.1).run s.2

def start (m : Machine) (x : W) : m.State := (m.entry, Tapes.isolated x)

/-- With the control and current symbol fixed the whole transition is
fixed. No off-head observation or movement of any other head occurs. -/
theorem local_step (m : Machine) {q q' : Control m.count} {t t' : Tapes}
    (h : m.next (q,t) = some (q',t')) :
    let r := m.fetch q
    ∃ a, r.select ((t.get r.tape).cell 0) = some a ∧ a.dst = q' ∧
      (∀ s, s ≠ r.tape → t'.get s = t.get s) ∧
      ∀ j : ℤ, (t'.get r.tape).cell j =
        if j + a.dir.offset = 0 then a.write else (t.get r.tape).cell (j + a.dir.offset) := by
  let r := m.fetch q
  change r.run t = some (q',t') at h
  obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  refine ⟨a, ?_, rfl, fun _ hs => Tapes.other _ hs _ _, ?_⟩
  · rwa [Tape.scanned] at ha
  · intro j
    rw [Tapes.same, Tape.local_shift]

/-- A replay counter requests a prefix of the computation; the transition
table does not contain, read, or update it. -/
def replay (m : Machine) : ℕ → m.State → m.State
  | 0, s => s
  | n+1, s => m.replay n ((m.next s).getD s)

def observe (m : Machine) (n : ℕ) (x : W) : Option Tapes :=
  let z := m.replay n (m.start x)
  match m.next z with
  | none => some z.2
  | some _ => none

theorem stopped (m : Machine) {s : m.State} (h : m.next s = none) (n : ℕ) :
    m.replay n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replay, h]; exact ih

end Machine

inductive Path (m : Machine) : m.State → m.State → ℕ → Prop
  | zero (s : m.State) : Path m s s 0
  | tick {s t u : m.State} {n : ℕ} (step : m.next s = some t) (rest : Path m t u n) :
      Path m s u (n+1)

namespace Path
variable {m : Machine} {x y z : m.State} {n k : ℕ}

theorem trans (a : Path m x y n) (b : Path m y z k) : Path m x z (n+k) := by
  induction a with
  | zero => rw [Nat.zero_add]; exact b
  | tick h _ ih => rw [Nat.succ_add]; exact .tick h (ih b)

theorem replay (h : Path m x y n) (extra : ℕ) :
    m.replay (n + extra) x = m.replay extra y := by
  induction h with
  | zero => rw [Nat.zero_add]
  | tick read _ ih => rw [Nat.succ_add, Machine.replay, read]; exact ih

theorem unique (a : Path m x y n) (b : Path m x z k)
    (hy : m.next y = none) (hz : m.next z = none) : y = z ∧ n = k := by
  induction a generalizing k with
  | zero =>
    cases b with
    | zero => exact ⟨rfl,rfl⟩
    | tick h _ => rw [hy] at h; contradiction
  | tick h _ ih =>
    cases b with
    | zero => rw [hz] at h; contradiction
    | tick e tail =>
      obtain rfl := Option.some.inj (h.symm.trans e)
      obtain ⟨eq, hn⟩ := ih tail hy
      exact ⟨eq, congrArg Nat.succ hn⟩

end Path

def Runs (m : Machine) (x y : W) (limit : ℕ) : Prop :=
  ∃ n ≤ limit, ∃ q, Path m (m.start x) (q, Tapes.isolated y) n ∧
    m.next (q, Tapes.isolated y) = none

namespace Runs
variable {m : Machine} {x y z : W} {n k : ℕ}

theorem mono (h : Runs m x y n) (hk : n ≤ k) : Runs m x y k := by
  obtain ⟨d, hd, rest⟩ := h
  exact ⟨d, hd.trans hk, rest⟩

theorem replay (h : Runs m x y n) (hk : n ≤ k) :
    m.observe k x = some (Tapes.isolated y) := by
  obtain ⟨d, hd, q, go, halt⟩ := h
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (hd.trans hk)
  rw [Machine.observe, go.replay a, m.stopped halt]
  simp only [halt]

theorem deterministic (a : Runs m x y n) (b : Runs m x z k) : y = z := by
  obtain ⟨_, _, _, first, hf⟩ := a
  obtain ⟨_, _, _, second, hs⟩ := b
  have e : y.map some = z.map some :=
    congrArg (fun s : m.State => s.2.main.right) (first.unique second hf hs).1
  exact (List.map_injective_iff.mpr (Option.some_injective Bool)) e

end Runs
end KSum.BT.One.Turing

/-!
# From a fixed stack table to a fixed four-tape table

The tapes have a single blank symbol besides the two data symbols.
Each stack occupies a consecutive word starting at its head, and all
cells to its left are blank. Pushing requires two transitions (move
left preserving the old symbol, then overwrite the new blank). Every
other nonhalting row requires just one transition. There is no extra
initialization and no final copying of the output.
-/

namespace KSum.BT.One.Turing

variable {n : ℕ}

/-- Phase zero is the original control. Phase one finishes a push. -/
def first (q : Fin n) : Row (Fin n) → Rule (Control n)
  | .halt => .table .main fun _ => none
  | .jump j => .table .main fun c => some ⟨(j,false), c, .stay⟩
  | .pop r j => .table r fun _ => some ⟨(j,false), none, .right⟩
  | .push r _ _ => .table r fun c => some ⟨(q,true), c, .left⟩
  | .branch r t a b => .table r fun c =>
    some ⟨((if t.eval c then a else b),false), c, .stay⟩

def second : Row (Fin n) → Rule (Control n)
  | .push r b j => .table r fun _ => some ⟨(j,false), some b, .stay⟩
  | _ => .table .main fun _ => none

abbrev lower (p : Program) : Machine where
  count := p.count
  entry := (p.entry,false)
  rows := List.ofFn (fun q : Fin p.count => (first q (p.fetch q), second (p.fetch q)))
  full := List.length_ofFn

theorem first_row (p : Program) (q : Fin p.count) :
    (lower p).fetch (q,false) = first q (p.fetch q) := by
  simp [Machine.fetch, lower]

theorem second_row (p : Program) (q : Fin p.count) :
    (lower p).fetch (q,true) = second (p.fetch q) := by
  simp [Machine.fetch, lower]

def embed (p : Program) (x : p.State) : (lower p).State :=
  ((x.1,false), Tapes.encode x.2)

theorem halts (p : Program) (x : p.State) (stop : p.next x = none) :
    (lower p).next (embed p x) = none := by
  obtain ⟨q, s⟩ := x
  change (p.fetch q).act s = none at stop
  change ((lower p).fetch (q,false)).run _ = _
  rw [first_row]
  cases eq : p.fetch q with
  | halt => rw [first, Rule.table_run]; rfl
  | _ => rw [eq, Row.act] at stop; contradiction

theorem one (p : Program) {x y : p.State} (h : p.next x = some y) :
    ∃ k ≤ 2, Path (lower p) (embed p x) (embed p y) k := by
  obtain ⟨q,s⟩ := x
  change (p.fetch q).act s = some y at h
  have source : (lower p).next (embed p (q,s)) =
      (first q (p.fetch q)).run (Tapes.encode s) := by
    change ((lower p).fetch (q,false)).run _ = _
    rw [first_row]
    rfl
  cases eq : p.fetch q <;> rw [eq, Row.act] at h <;> rw [eq] at source
  case halt => contradiction
  case jump j =>
    obtain rfl := Option.some.inj h
    refine ⟨1, by decide, .tick ?_ (.zero _)⟩
    rw [source, first, Rule.table_run, Option.map_some, Tapes.keep]
    rfl
  case pop r j =>
    obtain rfl := Option.some.inj h
    refine ⟨1, by decide, .tick ?_ (.zero _)⟩
    rw [source, first, Rule.table_run, Option.map_some, Tapes.pop]
    rfl
  case branch r t a b =>
    obtain rfl := Option.some.inj h
    refine ⟨1, by decide, .tick ?_ (.zero _)⟩
    rw [source, first, Rule.table_run, Option.map_some, Tapes.keep, Tapes.read, Tape.scan_word]
    rfl
  case push r b j =>
    obtain rfl := Option.some.inj h
    let moved := (Tapes.encode s).change r ((Tapes.encode s).get r).scan .left
    have a : (lower p).next (embed p (q,s)) = some ((q,true),moved) := by
      rw [source, first, Rule.table_run]
      rfl
    refine ⟨2, le_rfl, .tick a (.tick ?_ (.zero _))⟩
    change ((lower p).fetch (q,true)).run moved = _
    rw [second_row, eq, second, Rule.table_run, Option.map_some]
    dsimp only [moved]
    rw [Tapes.push]
    rfl

/-- Exactly two finite control phases per original state. -/
theorem control_count (p : Program) :
    Fintype.card (Control (lower p).count) = 2 * p.count := by
  simp [Control, lower, Nat.mul_comm]

theorem path (p : Program) {x y : p.State} {t : ℕ} (h : Steps p x y t) :
    ∃ k ≤ 2*t, Path (lower p) (embed p x) (embed p y) k := by
  induction h with
  | zero => exact ⟨0, le_rfl, .zero _⟩
  | cons step _ ih =>
    obtain ⟨a, ha, left⟩ := one p step
    obtain ⟨b, hb, right⟩ := ih
    exact ⟨a+b, by omega, left.trans right⟩

/-- Clean single-word input and output on tape one, with the other three
tapes completely blank. The initial and final head positions are at the
first symbol of the respective words (a blank for the empty word). -/
theorem simulate (p : Program) {x y : W} {b : ℕ} (h : One.Runs p x y b) :
    Runs (lower p) x y (2*b) := by
  obtain ⟨_, hn, q, steps, stop⟩ := h
  obtain ⟨k, hk, run⟩ := path p steps
  exact ⟨k, hk.trans (Nat.mul_le_mul_left _ hn), (q,false), run, halts p _ stop⟩

end KSum.BT.One.Turing

namespace KSum.BT.One

theorem Runs.turing {p : Program} {x y : W} {b : ℕ} (h : Runs p x y b) :
    Turing.Runs (Turing.lower p) x y (2*b) := Turing.simulate p h

theorem Works.turing {Γ : World} {f : Γ.I → W} (h : Works Γ f) :
    ∃ (m : Turing.Machine) (d : ℕ), ∀ i,
      Turing.Runs m (Γ.x i) (f i) ((Γ.n i + 2)^d) := by
  obtain ⟨p,d,go⟩ := h.sound
  refine ⟨Turing.lower p, d+1, fun i => (go i).turing.mono ?_⟩
  rw [pow_succ, Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left 2 _)

end KSum.BT.One

/-! ## Replaying the ordinary tape machine without a supplied time bound -/
namespace KSum.BT.One.Turing

namespace Machine

def follows (p : Machine) (y x : p.State) : Prop := p.next x = some y

structure Live (p : Machine) where
  state : p.State
  safe : Acc p.follows state

def toNext (p : Machine) (y x : Live p) := p.follows y.state x.state

theorem downward (p : Machine) : WellFounded p.toNext := by
  refine WellFounded.intro ?_
  rintro ⟨x, ax⟩
  induction ax with
  | intro a _ ih =>
    refine Acc.intro _ ?_
    intro y h
    exact ih y.state h

instance (p : Machine) : WellFoundedRelation p.Live := ⟨p.toNext, p.downward⟩

def finish (p : Machine) (s : Live p) : p.State :=
  match eq : p.next s.state with
  | none => s.state
  | some t => p.finish ⟨t, s.safe.inv eq⟩
termination_by s
decreasing_by exact eq

def Halts (p : Machine) (x : W) : Prop := Acc p.follows (p.start x)

def execute (p : Machine) (x : W) (h : p.Halts x) : Tapes :=
  (p.finish ⟨p.start x, h⟩).2

end Machine

namespace Path
variable {p : Machine} {s t : p.State} {n : ℕ}

theorem access (h : Path p s t n) (halt : p.next t = none) : Acc p.follows s := by
  induction h with
  | zero =>
    refine Acc.intro _ ?_
    intro y e
    unfold Machine.follows at e
    rw [halt] at e
    contradiction
  | tick step _ ih =>
    refine Acc.intro _ ?_
    intro y e
    obtain rfl := Option.some.inj (step.symm.trans e)
    exact ih halt

theorem finish (h : Path p s t n) (halt : p.next t = none) (a : Acc p.follows s) :
    p.finish ⟨s,a⟩ = t := by
  induction h with
  | zero =>
    rw [Machine.finish]
    split
    · rfl
    · rename_i bad
      rw [halt] at bad
      contradiction
  | tick step _ ih =>
    rw [Machine.finish]
    split
    · rename_i e
      rw [step] at e
      contradiction
    · rename_i e
      obtain rfl := Option.some.inj (step.symm.trans e)
      exact ih halt _

end Path

namespace Runs
variable {p : Machine} {x y : W} {n : ℕ}

theorem halts (h : Runs p x y n) : p.Halts x := by
  obtain ⟨_, _, _, path, halt⟩ := h
  exact path.access halt

theorem execute (h : Runs p x y n) (a : p.Halts x) : p.execute x a = Tapes.isolated y := by
  obtain ⟨_, _, _, path, halt⟩ := h
  exact congrArg (fun s : p.State => s.2) (path.finish halt a)

end Runs
end KSum.BT.One.Turing

namespace KSum.BT.One

theorem Works.turing_driver {Γ : World} {f : Γ.I → W} (h : Works Γ f) :
    ∃ (m : Turing.Machine) (d : ℕ), ∀ i,
      let bound := (Γ.n i+2)^d
      Turing.Runs m (Γ.x i) (f i) bound ∧
      (∃ a : m.Halts (Γ.x i), m.execute (Γ.x i) a = Turing.Tapes.isolated (f i)) ∧
      ∀ t ≥ bound, m.observe t (Γ.x i) = some (Turing.Tapes.isolated (f i)) := by
  obtain ⟨m,d,go⟩ := h.turing
  exact ⟨m, d, fun i => ⟨go i, ⟨(go i).halts, (go i).execute _⟩, fun _ le => (go i).replay le⟩⟩

end KSum.BT.One
