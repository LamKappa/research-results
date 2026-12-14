import Steiner.BitStrings

/-!
# A fixed four-stack machine with binary stack alphabets

A program is a finite table of instructions, with all destinations
bounded by the table size. The live control is one table index. Its four
stacks are not addressed by data. Each instruction jumps, halts, reads
one of the three possible top observations, removes a top bit if present,
or pushes a literal bit. A branch changes no stack. No code, host
function, time bound, or numerical input field occurs in a register.
-/

namespace KSum.BT.One

inductive Reg where
  | main | tmp | aux | saved
  deriving DecidableEq, Repr

inductive Test where
  | live | one
  deriving DecidableEq, Repr

/-- Empty, top zero and top one are the only observable stack states. -/
def Test.eval : Test → Option Bool → Bool
  | .live, x => x.isSome
  | .one, x => x.getD false

structure Store where
  main : W
  tmp : W
  aux : W
  saved : W
  deriving DecidableEq, Repr

namespace Store

def home (x saved : W) : Store := ⟨x, [], [], saved⟩

def word (s : Store) : Reg → W
  | .main => s.main
  | .tmp => s.tmp
  | .aux => s.aux
  | .saved => s.saved

def check (s : Store) (r : Reg) (t : Test) : Bool := t.eval (s.word r).head?

def pop (s : Store) : Reg → Store
  | .main => {s with main := s.main.tail}
  | .tmp => {s with tmp := s.tmp.tail}
  | .aux => {s with aux := s.aux.tail}
  | .saved => {s with saved := s.saved.tail}

def push (s : Store) (r : Reg) (b : Bool) : Store :=
  match r with
  | .main => {s with main := b :: s.main}
  | .tmp => {s with tmp := b :: s.tmp}
  | .aux => {s with aux := b :: s.aux}
  | .saved => {s with saved := b :: s.saved}

def volume (s : Store) : ℕ :=
  s.main.length + s.tmp.length + s.aux.length + s.saved.length

@[simp] theorem volume_home (x k : W) : (home x k).volume = x.length + k.length := by
  simp [volume, home]

theorem volume_pop (s : Store) (r : Reg) : (s.pop r).volume ≤ s.volume := by
  cases r <;> simp only [pop, volume, List.length_tail] <;> omega

theorem volume_push (s : Store) (r : Reg) (b : Bool) : (s.push r b).volume = s.volume + 1 := by
  cases r <;> simp only [push, volume, List.length_cons] <;> omega

end Store

/-- A row has no instructions as operands. All successor fields are
static addresses of the very same program. -/
inductive Row (Q : Type) where
  | halt
  | jump (q : Q)
  | push (r : Reg) (b : Bool) (q : Q)
  | pop (r : Reg) (q : Q)
  | branch (r : Reg) (t : Test) (yes no : Q)
  deriving DecidableEq, Repr

def Row.act {Q : Type} : Row Q → Store → Option (Q × Store)
  | .halt, _ => none
  | .jump q, s => some (q, s)
  | .push r b q, s => some (q, s.push r b)
  | .pop r q, s => some (q, s.pop r)
  | .branch r t u v, s => some ((if s.check r t then u else v), s)

structure Program where
  count : ℕ
  entry : Fin count
  rows : List (Row (Fin count))
  full : rows.length = count

namespace Program

abbrev State (p : Program) := Fin p.count × Store

def fetch (p : Program) (q : Fin p.count) : Row (Fin p.count) :=
  p.rows[q.val]'(p.full.symm ▸ q.isLt)

def start (p : Program) (x : W) : p.State := (p.entry, Store.home x [])

def next (p : Program) (z : p.State) : Option p.State := (p.fetch z.1).act z.2

/-- The instruction and the affected position are uniform over all data
at this control state. A read can only choose between two fixed successors. -/
theorem local_step (p : Program) (q : Fin p.count) :
    (∀ s, p.next (q,s) = none) ∨
    (∃ u, ∀ s, p.next (q,s) = some (u,s)) ∨
    (∃ r b u, ∀ s, p.next (q,s) = some (u, s.push r b)) ∨
    (∃ r u, ∀ s, p.next (q,s) = some (u, s.pop r)) ∨
    ∃ r t u v, ∀ s, p.next (q,s) =
      some ((if Test.eval t (s.word r).head? then u else v), s) := by
  simp only [next]
  cases p.fetch q with
  | halt => exact .inl fun _ => rfl
  | jump u => exact .inr (.inl ⟨u, fun _ => rfl⟩)
  | push r b u => exact .inr (.inr (.inl ⟨r, b, u, fun _ => rfl⟩))
  | pop r u => exact .inr (.inr (.inr (.inl ⟨r, u, fun _ => rfl⟩)))
  | branch r t u v => exact .inr (.inr (.inr (.inr ⟨r, t, u, v, fun _ => rfl⟩)))

/-- Fuel here only selects an observation time. It is never a field of
the program, live control, or transition relation. -/
def replay (p : Program) : ℕ → p.State → p.State
  | 0, z => z
  | n+1, z => p.replay n ((p.next z).getD z)

def observe (p : Program) (n : ℕ) (x : W) : Option W :=
  let z := p.replay n (p.start x)
  match p.next z with
  | none => some z.2.main
  | some _ => none

theorem growth (p : Program) {x y : p.State} (h : p.next x = some y) :
    y.2.volume ≤ x.2.volume + 1 := by
  unfold next at h
  cases hq : p.fetch x.1 with
  | halt => rw [hq] at h; contradiction
  | jump q =>
    rw [hq, Row.act] at h
    exact (Option.some.inj h) ▸ Nat.le_succ _
  | push r b q =>
    rw [hq, Row.act] at h
    rw [← Option.some.inj h]
    exact (Store.volume_push _ _ _).le
  | pop r q =>
    rw [hq, Row.act] at h
    rw [← Option.some.inj h]
    exact (Store.volume_pop _ _).trans (Nat.le_succ _)
  | branch r t q z =>
    rw [hq, Row.act] at h
    rw [← Option.some.inj h]
    exact Nat.le_succ _

theorem replay_volume (p : Program) (n : ℕ) (x : p.State) :
    (p.replay n x).2.volume ≤ x.2.volume + n := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [replay]
    cases h : p.next x with
    | none => exact (ih x).trans (by omega)
    | some y => exact (ih y).trans (by have := p.growth h; omega)

theorem stopped (p : Program) {x : p.State} (hx : p.next x = none) (n : ℕ) :
    p.replay n x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replay, hx]; exact ih

end Program

inductive Steps (p : Program) : p.State → p.State → ℕ → Prop
  | zero (x : p.State) : Steps p x x 0
  | cons {x y z : p.State} {n : ℕ} (step : p.next x = some y) (tail : Steps p y z n) :
      Steps p x z (n + 1)

namespace Steps
variable {p : Program} {x y z w : p.State} {n m : ℕ}

theorem single (h : p.next x = some y) : Steps p x y 1 := .cons h (.zero y)

theorem trans (left : Steps p x y n) (right : Steps p y z m) : Steps p x z (n+m) := by
  induction left with
  | zero => rw [zero_add]; exact right
  | cons step _ ih => rw [Nat.succ_add]; exact .cons step (ih right)

theorem replay (h : Steps p x y n) (extra : ℕ) :
    p.replay (n+extra) x = p.replay extra y := by
  induction h with
  | zero => rw [zero_add]
  | cons step _ ih =>
    rw [Nat.succ_add, Program.replay, step]
    exact ih

theorem unique (left : Steps p x y n) (right : Steps p x z m)
    (hy : p.next y = none) (hz : p.next z = none) : y = z ∧ n = m := by
  induction left generalizing m with
  | zero =>
    cases right with
    | zero => exact ⟨rfl, rfl⟩
    | cons h _ => rw [hy] at h; contradiction
  | cons step _ ih =>
    cases right with
    | zero => rw [hz] at step; contradiction
    | cons step' tail =>
      rw [step] at step'
      obtain rfl := Option.some.inj step'
      obtain ⟨he, hn⟩ := ih tail hy
      exact ⟨he, congrArg Nat.succ hn⟩

end Steps

/-- Count real transitions up to the halt state. Only the output word
on the main stack remains, all three other stacks must be empty. -/
def Runs (p : Program) (x y : W) (limit : ℕ) : Prop :=
  ∃ n ≤ limit, ∃ q : Fin p.count,
    Steps p (p.start x) (q, Store.home y []) n ∧ p.next (q, Store.home y []) = none

namespace Runs
variable {p : Program} {x y z : W} {n m : ℕ}

theorem mono (h : Runs p x y n) (e : n ≤ m) : Runs p x y m := by
  obtain ⟨t, ht, rest⟩ := h
  exact ⟨t, ht.trans e, rest⟩

theorem deterministic (l : Runs p x y n) (r : Runs p x z m) : y = z := by
  obtain ⟨_, _, _, left, hl⟩ := l
  obtain ⟨_, _, _, right, hr⟩ := r
  exact congrArg (fun s : p.State => s.2.main) (left.unique right hl hr).1

theorem replay (h : Runs p x y n) (e : n ≤ m) : p.observe m x = some y := by
  obtain ⟨t, ht, q, path, halt⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (ht.trans e)
  rw [Program.observe, path.replay d, p.stopped halt]
  simp only [halt]; rfl

theorem space (h : Runs p x y n) (j : ℕ) :
    (p.replay j (p.start x)).2.volume ≤ x.length + n := by
  have limit (k : ℕ) (hk : k ≤ n) :
      (p.replay k (p.start x)).2.volume ≤ x.length + n := by
    have a := p.replay_volume k (p.start x)
    simpa only [Program.start, Store.volume_home, List.length_nil, Nat.add_zero] using
      a.trans (Nat.add_le_add_left hk _)
  rcases le_total j n with e | e
  · exact limit j e
  obtain ⟨t, ht, q, path, halt⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (ht.trans e)
  have b := limit t ht
  rw [path.replay, p.stopped halt]
  have same := path.replay 0
  rw [Nat.add_zero, Program.replay] at same
  rwa [same] at b

end Runs
end KSum.BT.One

/-!
# A finite-control compilation of structured commands

The continuation lists here are compile-time labels. After compilation
the only control data are elements of Fin p.count. A sequence executes
one jump; a while executes one branch per test, including the final test.
All other costs count exactly one table transition per elementary action.
-/

namespace KSum.BT.One

inductive Cmd where
  | skip
  | push (r : Reg) (b : Bool)
  | pop (r : Reg)
  | seq (a b : Cmd)
  | branch (r : Reg) (test : Test) (yes no : Cmd)
  | loop (r : Reg) (test : Test) (body : Cmd)
  deriving DecidableEq, Repr

inductive Exec : Cmd → Store → Store → ℕ → Prop
  | skip (s : Store) : Exec .skip s s 1
  | push (s : Store) (r : Reg) (b : Bool) : Exec (.push r b) s (s.push r b) 1
  | pop (s : Store) (r : Reg) : Exec (.pop r) s (s.pop r) 1
  | seq {a b s u t n m} (left : Exec a s u n) (right : Exec b u t m) :
      Exec (.seq a b) s t (n+m+1)
  | yes {r test a b s t n} (read : Store.check s r test = true) (body : Exec a s t n) :
      Exec (.branch r test a b) s t (n+1)
  | no {r test a b s t n} (read : Store.check s r test = false) (body : Exec b s t n) :
      Exec (.branch r test a b) s t (n+1)
  | done {r test a s} (read : Store.check s r test = false) : Exec (.loop r test a) s s 1
  | more {r test a s u t n m} (read : Store.check s r test = true)
      (first : Exec a s u n) (rest : Exec (.loop r test a) u t m) :
      Exec (.loop r test a) s t (n+m+1)

namespace Cmd
abbrev Label := List Cmd

def layout : Cmd → Label → List Label
  | .seq a b, k => (.seq a b :: k) :: (layout a (b :: k) ++ layout b k)
  | .branch r t a b, k => (.branch r t a b :: k) :: (layout a k ++ layout b k)
  | .loop r t a, k => (.loop r t a :: k) :: layout a (.loop r t a :: k)
  | c, k => [c :: k]

def labels (c : Cmd) := [] :: c.layout []

theorem entry_mem (c : Cmd) (k : Label) : (c :: k) ∈ c.layout k := by
  cases c <;> exact List.mem_cons_self

/-- Label resolution is static. The default value is immaterial for
the compiled traces, as verified by exec_steps below. -/
def addr (c : Cmd) (k : Label) : Fin c.labels.length :=
  if h : k ∈ c.labels then ⟨c.labels.idxOf k, List.idxOf_lt_length_iff.mpr h⟩
  else ⟨0, Nat.succ_pos _⟩

def emit (c : Cmd) : Label → Row (Fin c.labels.length)
  | [] => .halt
  | .skip :: k => .jump (c.addr k)
  | .push r b :: k => .push r b (c.addr k)
  | .pop r :: k => .pop r (c.addr k)
  | .seq a b :: k => .jump (c.addr (a :: b :: k))
  | .branch r t a b :: k => .branch r t (c.addr (a :: k)) (c.addr (b :: k))
  | .loop r t a :: k => .branch r t (c.addr (a :: .loop r t a :: k)) (c.addr k)

def compile (c : Cmd) : Program :=
  ⟨c.labels.length, c.addr [c], c.labels.map c.emit, List.length_map _⟩

theorem lookup (c : Cmd) (k : Label) (hk : k ∈ c.labels) :
    c.compile.fetch (c.addr k) = c.emit k := by
  unfold Program.fetch
  simp only [compile, addr, dite_eq_left hk, List.getElem_map, List.getElem_idxOf]

theorem act (c : Cmd) (k : Label) (hk : k ∈ c.labels) (s : Store) :
    c.compile.next (c.addr k, s) = (c.emit k).act s := by
  exact congrArg (fun i => i.act s) (c.lookup k hk)

end Cmd

variable {a b : Cmd} {s t u : Store} {n m : ℕ}

/-- Independent of the continuation, the big-step cost is exactly the
number of flat table transitions from the block entry to its exit. -/
theorem exec_steps (h : Exec a s t n) (c : Cmd) (k : Cmd.Label)
    (room : a.layout k ⊆ c.labels) :
    Steps c.compile (c.addr (a :: k), s) (c.addr k, t) n := by
  induction h generalizing k with
  | skip s => exact Steps.single (c.act _ (room (Cmd.entry_mem _ _)) s)
  | push s r bit => exact Steps.single (c.act _ (room (Cmd.entry_mem _ _)) s)
  | pop s r => exact Steps.single (c.act _ (room (Cmd.entry_mem _ _)) s)
  | @seq a b s u t n m _ _ left right =>
    have hl := left (b :: k) (fun _ hm => room
      (List.mem_cons_of_mem _ (List.mem_append_left _ hm)))
    have hr := right k (fun _ hm => room
      (List.mem_cons_of_mem _ (List.mem_append_right _ hm)))
    exact .cons (c.act _ (room (Cmd.entry_mem _ _)) s) (hl.trans hr)
  | @yes r test a b s t n read _ ih =>
    refine .cons ?_ (ih k (fun _ hm => room
      (List.mem_cons_of_mem _ (List.mem_append_left _ hm))))
    rw [c.act _ (room (Cmd.entry_mem _ _)), Cmd.emit, Row.act, read]
    rfl
  | @no r test a b s t n read _ ih =>
    refine .cons ?_ (ih k (fun _ hm => room
      (List.mem_cons_of_mem _ (List.mem_append_right _ hm))))
    rw [c.act _ (room (Cmd.entry_mem _ _)), Cmd.emit, Row.act, read]
    rfl
  | @done r test a s read =>
    apply Steps.single
    rw [c.act _ (room (Cmd.entry_mem _ _)), Cmd.emit, Row.act, read]
    rfl
  | @more r test a s u t n m read _ _ head tail =>
    have hh := head (.loop r test a :: k) (fun _ hm => room (List.mem_cons_of_mem _ hm))
    refine .cons ?_ (hh.trans (tail k room))
    rw [c.act _ (room (Cmd.entry_mem _ _)), Cmd.emit, Row.act, read]
    rfl

/-- An upper bound carried together with an exact execution. -/
def Within (a : Cmd) (s t : Store) (n : ℕ) : Prop :=
  ∃ steps ≤ n, Exec a s t steps

namespace Within

theorem mono (h : Within a s t n) (e : n ≤ m) : Within a s t m := by
  obtain ⟨d, hd, run⟩ := h
  exact ⟨d, hd.trans e, run⟩

theorem skip (s : Store) : Within .skip s s 1 := ⟨1, le_rfl, .skip _⟩

theorem push (s : Store) (r : Reg) (b : Bool) :
    Within (.push r b) s (s.push r b) 1 := ⟨1, le_rfl, .push ..⟩

theorem pop (s : Store) (r : Reg) : Within (.pop r) s (s.pop r) 1 :=
  ⟨1, le_rfl, .pop ..⟩

theorem seq (hl : Within a s u n) (hr : Within b u t m) :
    Within (.seq a b) s t (n+m+1) := by
  obtain ⟨i, hi, l⟩ := hl
  obtain ⟨j, hj, r⟩ := hr
  exact ⟨_, Nat.succ_le_succ (Nat.add_le_add hi hj), .seq l r⟩

variable {r : Reg} {v : Test}

theorem yes (test : s.check r v = true) (h : Within a s t n) :
    Within (.branch r v a b) s t (n+1) := by
  obtain ⟨i, hi, e⟩ := h
  exact ⟨_, Nat.succ_le_succ hi, .yes test e⟩

theorem no (test : s.check r v = false) (h : Within b s t n) :
    Within (.branch r v a b) s t (n+1) := by
  obtain ⟨i, hi, e⟩ := h
  exact ⟨_, Nat.succ_le_succ hi, .no test e⟩

theorem done (test : s.check r v = false) : Within (.loop r v a) s s 1 :=
  ⟨1, le_rfl, .done test⟩

theorem more (test : s.check r v = true) (h : Within a s u n)
    (k : Within (.loop r v a) u t m) : Within (.loop r v a) s t (n+m+1) := by
  obtain ⟨i, hi, x⟩ := h
  obtain ⟨j, hj, y⟩ := k
  exact ⟨_, Nat.succ_le_succ (Nat.add_le_add hi hj), .more test x y⟩

theorem volume (h : Within a s t n) : t.volume ≤ s.volume + n := by
  obtain ⟨i, hi, e⟩ := h
  have path := exec_steps e a [] (fun _ hm => List.mem_cons_of_mem _ hm)
  have value := path.replay 0
  rw [Nat.add_zero, Program.replay] at value
  have v := a.compile.replay_volume i (a.addr [a], s)
  rw [value] at v
  exact v.trans (Nat.add_le_add_left hi _)

theorem run {x y : W} (h : Within a (Store.home x []) (Store.home y []) n) :
    Runs a.compile x y n := by
  obtain ⟨i, hi, e⟩ := h
  exact ⟨i, hi, a.addr [], exec_steps e a [] (fun _ hm => List.mem_cons_of_mem _ hm),
    a.act [] List.mem_cons_self _⟩

end Within
end KSum.BT.One

/-!
# Reading and moving words one bit at a time

All functions of stores in the following proofs are notation for
register invariants. Their only use is to instantiate the same proof
at different *fixed* source and destination registers. The commands
themselves contain only tests, jumps, and one-bit pushes and pops.
-/

namespace KSum.BT.One.Bits
open Store

def clear (r : Reg) : Cmd := .loop r .live (.pop r)

theorem clear_spec {r : Reg} (cfg : W → Store)
    (view : ∀ x, (cfg x).word r = x)
    (del : ∀ b x, (cfg (b :: x)).pop r = cfg x) (x : W) :
    Within (clear r) (cfg x) (cfg []) (2 * x.length + 1) := by
  induction x with
  | nil => exact Within.done (by rw [check, view]; rfl)
  | cons b x ih =>
    have one : Within (.pop r) (cfg (b :: x)) (cfg x) 1 := by
      rw [← del b x]
      exact Within.pop _ _
    have h : (cfg (b :: x)).check r .live = true := by rw [check, view]; rfl
    exact (Within.more h one ih).mono (by rw [List.length_cons]; omega)

/-- This is compile-time expansion of a literal into control states. -/
def literal : W → Cmd
  | [] => .skip
  | b :: x => .seq (literal x) (.push .main b)

theorem literal_spec (x k : W) :
    Within (literal x) (home [] k) (home x k) (2*x.length + 1) := by
  induction x with
  | nil => exact Within.skip _
  | cons b x ih =>
    exact (ih.seq (Within.push _ .main b)).mono (by rw [List.length_cons]; omega)

def takeBit (r s : Reg) (b : Bool) : Cmd :=
  .seq (.pop r) (.push s b)

def takeCode (r s : Reg) (b : Bool) : Cmd :=
  .seq (.pop r) (.seq (.push s b) (.push s true))

def takeBoth (r s t : Reg) (b : Bool) : Cmd :=
  .seq (.pop r) (.seq (.push s b) (.seq (.push t b) (.push t true)))

def move (r s : Reg) : Cmd :=
  .loop r .live (.branch r .one (takeBit r s true) (takeBit r s false))

def code (r s : Reg) : Cmd :=
  .loop r .live (.branch r .one (takeCode r s true) (takeCode r s false))

def copy (r s t : Reg) : Cmd :=
  .loop r .live (.branch r .one (takeBoth r s t true) (takeBoth r s t false))

private theorem inspect {r : Reg} {s t : Store} {b : Bool} {x : W} {n : ℕ}
    (p : Bool → Cmd) (read : s.word r = b :: x) (act : Within (p b) s t n) :
    Within (.branch r .one (p true) (p false)) s t (n+1) := by
  cases b
  · exact Within.no (by rw [check, read]; rfl) act
  · exact Within.yes (by rw [check, read]; rfl) act

private theorem drain {r : Reg} (cfg : W → W → Store) (p : Bool → Cmd) (fee : ℕ)
    (view : ∀ x y, (cfg x y).word r = x)
    (act : ∀ b x y, Within (p b) (cfg (b::x) y) (cfg x (b::y)) fee)
    (x y : W) :
    Within (.loop r .live (.branch r .one (p true) (p false)))
      (cfg x y) (cfg [] (x.reverse ++ y)) ((fee+2)*x.length + 1) := by
  induction x generalizing y with
  | nil => exact Within.done (by rw [check, view]; rfl)
  | cons b x ih =>
    have one := inspect p (view (b :: x) y) (act b x y)
    have test : (cfg (b :: x) y).check r .live = true := by rw [check, view]; rfl
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact (Within.more test one (ih (b :: y))).mono
      (by rw [List.length_cons, Nat.mul_succ]; omega)

theorem move_spec {r s : Reg} (cfg : W → W → Store)
    (view : ∀ x y, (cfg x y).word r = x)
    (act : ∀ b x y, ((cfg (b::x) y).pop r).push s b = cfg x (b::y))
    (x y : W) :
    Within (move r s) (cfg x y) (cfg [] (x.reverse ++ y)) (5*x.length+1) := by
  apply drain cfg (takeBit r s) 3 view _ x y
  intro b u v
  rw [← act b u v]
  exact (Within.pop _ r).seq (Within.push _ s b)

theorem code_spec {r s : Reg} (cfg : W → W → Store)
    (view : ∀ x y, (cfg x y).word r = x)
    (act : ∀ b x y, (((cfg (b::x) y).pop r).push s b).push s true = cfg x (b::y))
    (x y : W) :
    Within (code r s) (cfg x y) (cfg [] (x.reverse ++ y)) (7*x.length+1) := by
  apply drain cfg (takeCode r s) 5 view _ x y
  intro b u v
  rw [← act b u v]
  exact (Within.pop _ r).seq ((Within.push _ s b).seq (Within.push _ s true))

theorem copy_spec {r s t : Reg} (cfg : W → W → Store)
    (view : ∀ x y, (cfg x y).word r = x)
    (act : ∀ b x y,
      ((((cfg (b::x) y).pop r).push s b).push t b).push t true = cfg x (b::y))
    (x y : W) :
    Within (copy r s t) (cfg x y) (cfg [] (x.reverse ++ y)) (9*x.length+1) := by
  apply drain cfg (takeBoth r s t) 7 view _ x y
  intro b u v
  rw [← act b u v]
  exact (Within.pop _ r).seq ((Within.push _ s b).seq
    ((Within.push _ t b).seq (Within.push _ t true)))

def takePair (r s : Reg) : Cmd :=
  .seq (.pop r) (.branch r .one (takeBit r s true) (takeBit r s false))

/-- Read the leading escaped field. The terminal zero is removed by
the last pop. No bit of the unescaped suffix needs to be inspected. -/
def extract (r s : Reg) : Cmd :=
  .seq (.loop r .one (takePair r s)) (.pop r)

theorem extract_spec {r s : Reg} (cfg : W → W → Store)
    (view : ∀ x y, (cfg x y).word r = x)
    (del : ∀ b x y, (cfg (b::x) y).pop r = cfg x y)
    (act : ∀ b x y, ((cfg (b::x) y).pop r).push s b = cfg x (b::y))
    (x y z : W) :
    Within (extract r s) (cfg (pack x z) y) (cfg z (x.reverse ++ y)) (7*x.length+3) := by
  have loop (w v : W) :
      Within (.loop r .one (takePair r s))
        (cfg (pack w z) v) (cfg (false::z) (w.reverse ++ v)) (7*w.length+1) := by
    induction w generalizing v with
    | nil => exact Within.done (by rw [check, view]; rfl)
    | cons b w ih =>
      have first : Within (.pop r) (cfg (pack (b::w) z) v) (cfg (b :: pack w z) v) 1 := by
        rw [← del true (b :: pack w z) v]
        exact Within.pop _ _
      have bit : Within (takeBit r s b) (cfg (b :: pack w z) v)
          (cfg (pack w z) (b::v)) 3 := by
        rw [← act b (pack w z) v]
        exact (Within.pop _ r).seq (Within.push _ s b)
      have step := first.seq (inspect (takeBit r s) (view _ _) bit)
      have test : (cfg (pack (b::w) z) v).check r .one = true := by rw [check, view]; rfl
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact (Within.more test step (ih (b::v))).mono (by rw [List.length_cons]; omega)
  have last : Within (.pop r) (cfg (false::z) (x.reverse ++ y))
      (cfg z (x.reverse ++ y)) 1 := by
    rw [← del false z (x.reverse ++ y)]
    exact Within.pop _ _
  exact (loop x y).seq last

end KSum.BT.One.Bits

/-!
# A saved-word stack discipline with four fixed registers

During a call the saved stack may have any contents. The two scratch
stacks are empty on entry and return. Saving one more word occupies its
escaped representation above the old data. No unbounded stack name,
pointer, or return address is encoded there.
-/

namespace KSum.BT.One.Bits
open Store

theorem clearMain (x t a k : W) :
    Within (clear .main) ⟨x,t,a,k⟩ ⟨[],t,a,k⟩ (2*x.length+1) :=
  clear_spec (fun w => ⟨w,t,a,k⟩) (fun _ => rfl) (fun _ _ => rfl) x

theorem clearTmp (x t a k : W) :
    Within (clear .tmp) ⟨x,t,a,k⟩ ⟨x,[],a,k⟩ (2*t.length+1) :=
  clear_spec (fun w => ⟨x,w,a,k⟩) (fun _ => rfl) (fun _ _ => rfl) t

theorem mainToTmp (x k : W) :
    Within (move .main .tmp) (home x k) ⟨[],x.reverse,[],k⟩ (5*x.length+1) := by
  simpa only [home, List.append_nil] using move_spec (r := .main) (s := .tmp)
    (fun a b => ⟨a,b,[],k⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) x []

theorem tmpToMain (x y a k : W) :
    Within (move .tmp .main) ⟨y,x.reverse,a,k⟩ ⟨x++y,[],a,k⟩ (5*x.length+1) := by
  simpa only [List.reverse_reverse, List.length_reverse] using move_spec (r := .tmp) (s := .main)
    (fun s t => ⟨t,s,a,k⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) x.reverse y

theorem mainToAux (x k : W) :
    Within (move .main .aux) (home x k) ⟨[],[],x.reverse,k⟩ (5*x.length+1) := by
  simpa only [home, List.append_nil] using move_spec (r := .main) (s := .aux)
    (fun a b => ⟨a,[],b,k⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) x []

theorem extractMain (x y k : W) :
    Within (extract .main .tmp) (home (pack x y) k) ⟨y,x.reverse,[],k⟩ (7*x.length+3) := by
  simpa only [home, List.append_nil] using extract_spec (r := .main) (s := .tmp)
    (fun s t => ⟨s,t,[],k⟩) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) x [] y

theorem extractSaved (x y a k : W) :
    Within (extract .saved .tmp) ⟨y,[],a,pack x k⟩ ⟨y,x.reverse,a,k⟩ (7*x.length+3) := by
  simpa only [List.append_nil] using extract_spec (r := .saved) (s := .tmp)
    (fun s t => ⟨y,t,a,s⟩) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) x [] k

def rev : Cmd := .seq (move .main .tmp) (.seq (move .tmp .aux) (move .aux .main))

theorem rev_spec (x k : W) : Within rev (home x k) (home x.reverse k) (15*x.length+5) := by
  have second : Within (move .tmp .aux) ⟨[],x.reverse,[],k⟩ ⟨[],[],x,k⟩ (5*x.length+1) := by
    simpa only [List.reverse_reverse, List.append_nil, List.length_reverse] using
      move_spec (r := .tmp) (s := .aux) (fun s t => ⟨[],s,t,k⟩)
        (fun _ _ => rfl) (fun _ _ _ => rfl) x.reverse []
  have third : Within (move .aux .main) ⟨[],[],x,k⟩ (home x.reverse k) (5*x.length+1) := by
    simpa only [home, List.append_nil] using move_spec (r := .aux) (s := .main)
      (fun s t => ⟨t,[],s,k⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) x []
  exact ((mainToTmp x k).seq (second.seq third)).mono (by omega)

def duplicate : Cmd :=
  .seq (move .main .tmp) (.seq (.push .saved false) (copy .tmp .main .saved))

theorem duplicate_spec (x k : W) :
    Within duplicate (home x k) (home x (pack x k)) (14*x.length+5) := by
  have both : Within (copy .tmp .main .saved) ⟨[],x.reverse,[],false::k⟩
      (home x (pack x k)) (9*x.length+1) := by
    simpa only [home, pack, esc, List.singleton_append, List.reverse_reverse,
      List.append_nil, List.length_reverse] using
      copy_spec (r := .tmp) (s := .main) (t := .saved)
        (fun s t => ⟨t,s,[],pack t k⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) x.reverse []
  exact ((mainToTmp x k).seq ((Within.push _ .saved false).seq both)).mono (by omega)

def restore : Cmd := .seq (extract .saved .tmp) (move .tmp .main)

/-- Prepend the first saved word to the main stack. The auxiliary
register is untouched, so the same code also works during an exchange. -/
theorem restore_spec (x y a k : W) :
    Within restore ⟨y,[],a,pack x k⟩ ⟨x++y,[],a,k⟩ (12*x.length+5) :=
  ((extractSaved x y a k).seq (tmpToMain x y a k)).mono (by omega)

def swap : Cmd :=
  .seq (move .main .aux) (.seq restore (.seq (.push .saved false) (code .aux .saved)))

theorem swap_spec (x y k : W) :
    Within swap (home y (pack x k)) (home x (pack y k)) (12*x.length+12*y.length+11) := by
  have get := restore_spec x [] y.reverse k
  rw [List.append_nil] at get
  have save : Within (code .aux .saved) ⟨x,[],y.reverse,false::k⟩
      (home x (pack y k)) (7*y.length+1) := by
    simpa only [home, pack, esc, List.singleton_append, List.reverse_reverse,
      List.append_nil, List.length_reverse] using
      code_spec (r := .aux) (s := .saved)
        (fun s t => ⟨x,[],s,pack t k⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) y.reverse []
  exact ((mainToAux y (pack x k)).seq
    (get.seq ((Within.push _ .saved false).seq save))).mono (by omega)

def rebuild : Cmd :=
  .seq (extract .saved .tmp) (.seq (.push .main false) (code .tmp .main))

theorem rebuild_spec (x y k : W) :
    Within rebuild (home y (pack x k)) (home (pack x y) k) (14*x.length+7) := by
  have put : Within (code .tmp .main) ⟨false::y,x.reverse,[],k⟩
      (home (pack x y) k) (7*x.length+1) := by
    simpa only [home, pack, esc, List.singleton_append, List.reverse_reverse,
      List.append_nil, List.length_reverse] using
      code_spec (r := .tmp) (s := .main)
        (fun s t => ⟨pack t y,s,[],k⟩) (fun _ _ => rfl) (fun _ _ _ => rfl) x.reverse []
  exact ((extractSaved x y [] k).seq ((Within.push _ .main false).seq put)).mono (by omega)

def first : Cmd :=
  .seq (extract .main .tmp) (.seq (clear .main) (move .tmp .main))

theorem first_spec (x y k : W) :
    Within first (home (pack x y) k) (home x k) (12*x.length+2*y.length+7) := by
  have last := tmpToMain x [] [] k
  rw [List.append_nil] at last
  exact ((extractMain x y k).seq ((clearMain y x.reverse [] k).seq last)).mono (by omega)

def second : Cmd := .seq (extract .main .tmp) (clear .tmp)

theorem second_spec (x y k : W) :
    Within second (home (pack x y) k) (home y k) (9*x.length+5) := by
  have h := clearTmp y x.reverse [] k
  rw [List.length_reverse] at h
  exact ((extractMain x y k).seq h).mono (by omega)

def replace (y : W) : Cmd := .seq (clear .main) (literal y)

theorem replace_spec (x y k : W) :
    Within (replace y) (home x k) (home y k) (2*x.length + 2*y.length + 3) :=
  ((clearMain x [] [] k).seq (literal_spec y k)).mono (by omega)

/-- One test, followed by complete erasure of the input and writing a bit. -/
def ask (t : Test) (yes no : Bool) : Cmd :=
  .branch .main t (replace [yes]) (replace [no])

theorem ask_spec (t : Test) (yes no : Bool) (x k : W) :
    Within (ask t yes no) (home x k)
      (home [if t.eval x.head? then yes else no] k) (2*x.length + 6) := by
  cases h : t.eval x.head? with
  | true => exact Within.yes h (replace_spec x [yes] k)
  | false => exact Within.no h (replace_spec x [no] k)

end KSum.BT.One.Bits

/-!
# Composing calls without extra registers

The saved suffix is universally quantified. Program composition never
needs to increase the number of stacks. Every branch condition and
every loop decision is computed in the same fixed instruction set.
-/

namespace KSum.BT.One
open Store

/-- Input and output use the main stack. The scratch stacks are empty,
and the contents below the top call are preserved literally. -/
def Tracks (p : Cmd) (x y : W) (n : ℕ) : Prop :=
  ∀ k, Within p (home x k) (home y k) n

namespace Tracks
variable {p q : Cmd} {x y z : W} {n m : ℕ}

theorem mono (h : Tracks p x y n) (le : n ≤ m) : Tracks p x y m :=
  fun k => (h k).mono le

theorem length (h : Tracks p x y n) : y.length ≤ x.length + n := by
  simpa using (h []).volume

theorem seq (h : Tracks p x y n) (g : Tracks q y z m) :
    Tracks (.seq p q) x z (n+m+1) := fun k => (h k).seq (g k)

theorem push (x : W) (b : Bool) : Tracks (.push .main b) x (b::x) 1 :=
  fun _ => Within.push _ _ _

theorem pop (x : W) : Tracks (.pop .main) x x.tail 1 :=
  fun _ => Within.pop _ _

theorem empty (x : W) : Tracks (Bits.ask .live false true) x [x.isEmpty] (2*x.length+6) := by
  intro k
  cases x <;> exact Bits.ask_spec .live false true _ _

theorem head (x : W) : Tracks (Bits.ask .one true false) x [x.headD false] (2*x.length+6) := by
  intro k
  cases x with
  | nil => exact Bits.ask_spec .one true false [] k
  | cons b x => cases b <;> exact Bits.ask_spec .one true false _ _

/-- p and q each get the same input. Only the first output has to be
held aside while computing the second. -/
def binary (p q finish : Cmd) : Cmd :=
  .seq Bits.duplicate (.seq p (.seq Bits.swap (.seq q finish)))

private theorem combine (h : Tracks p x y n) (g : Tracks q x z m)
    (finish : Cmd) (out : W)
    (last : ∀ k, Within finish (home z (pack y k)) (home out k) (14*y.length+7)) :
    Tracks (binary p q finish) x out (52*x.length+27*n+m+27) := by
  intro k
  have full := (Bits.duplicate_spec x k).seq ((h (pack x k)).seq
    ((Bits.swap_spec x y k).seq ((g (pack y k)).seq (last k))))
  exact full.mono (by have := h.length; omega)

theorem append (h : Tracks p x y n) (g : Tracks q x z m) :
    Tracks (binary p q Bits.restore) x (y++z) (52*x.length+27*n+m+27) :=
  combine h g _ _ fun k => (Bits.restore_spec y z [] k).mono (by omega)

theorem pair (h : Tracks p x y n) (g : Tracks q x z m) :
    Tracks (binary p q Bits.rebuild) x (pack y z) (52*x.length+27*n+m+27) :=
  combine h g _ _ (Bits.rebuild_spec y z)

theorem first (x y : W) : Tracks Bits.first (pack x y) x (12*(pack x y).length+7) :=
  fun k => (Bits.first_spec x y k).mono (by rw [length_pack]; omega)

theorem second (x y : W) : Tracks Bits.second (pack x y) y (9*(pack x y).length+5) :=
  fun k => (Bits.second_spec x y k).mono (by rw [length_pack]; omega)

/-- The condition leaves one bit, which is removed before restoring
the input. Only one of the branch bodies is executed. -/
def reload : Cmd := .seq (.pop .main) Bits.restore

theorem reload_spec (b : Bool) (x k : W) :
    Within reload (home [b] (pack x k)) (home x k) (12*x.length+7) := by
  have restore := Bits.restore_spec x [] [] k
  rw [List.append_nil] at restore
  exact ((Within.pop _ .main).seq restore).mono (by omega)

def conditional (c p q : Cmd) : Cmd :=
  .seq Bits.duplicate (.seq c (.branch .main .one (.seq reload p) (.seq reload q)))

theorem yes {c : Cmd} (test : Tracks c x [true] n) (h : Tracks p x y m) (q : Cmd) :
    Tracks (conditional c p q) x y (26*x.length+n+m+16) := by
  intro k
  have arm := (reload_spec true x k).seq (h k)
  have choose := Within.yes (r := .main) (v := .one) (b := .seq reload q) rfl arm
  exact ((Bits.duplicate_spec x k).seq ((test (pack x k)).seq choose)).mono (by omega)

theorem no {c : Cmd} (test : Tracks c x [false] n) (p : Cmd) (h : Tracks q x y m) :
    Tracks (conditional c p q) x y (26*x.length+n+m+16) := by
  intro k
  have arm := (reload_spec false x k).seq (h k)
  have choose := Within.no (r := .main) (v := .one) (a := .seq reload p) rfl arm
  exact ((Bits.duplicate_spec x k).seq ((test (pack x k)).seq choose)).mono (by omega)

/-- The rounds count occurs only in the proof. The executable tests a
decision bit produced by the body itself, including on the last call. -/
def cycle (body : Cmd) : Cmd :=
  .loop .main .one (.seq (.pop .main) body)

def repeatCall (start body : Cmd) : Cmd :=
  .seq start (.seq body (.seq (cycle body) (.pop .main)))

private theorem cycle_spec (w : ℕ → W) (h : ℕ)
    (step : ∀ j ≤ h, Tracks q (w j) (answer h w j) m)
    (k : W) (i r : ℕ) (rem : i + r = h) :
    Within (cycle q) (home (answer h w i) k) (home (false :: w h) k) (r * (m + 3) + 1) := by
  induction r generalizing i with
  | zero =>
    have eq : i = h := by omega
    rw [eq, answer, ite_eq_right (lt_irrefl h), Nat.zero_mul]
    exact Within.done rfl
  | succ r ih =>
    have hi : i < h := by omega
    rw [answer, ite_eq_left hi]
    have first : Within (.seq (.pop .main) q) (home (true :: w (i+1)) k)
        (home (answer h w (i+1)) k) (1 + m + 1) :=
      (Within.pop _ .main).seq (step (i+1) hi k)
    have rest := ih (i+1) (by omega)
    exact (Within.more (r := .main) (v := .one) rfl first rest).mono
      (by rw [Nat.succ_mul]; omega)

theorem loop (w : ℕ → W) (h : ℕ) (start : Tracks p x (w 0) n)
    (step : ∀ j ≤ h, Tracks q (w j) (answer h w j) m) :
    Tracks (repeatCall p q) x (w h) (n + m + h * (m+3) + 5) := by
  intro k
  have rounds := cycle_spec w h step k 0 h (Nat.zero_add _)
  have last := rounds.seq (Within.pop _ .main)
  exact ((start k).seq ((step 0 (Nat.zero_le _) k).seq last)).mono (by omega)

end Tracks
end KSum.BT.One

/-!
# Executing the flat table without a fuel parameter

Accessibility is a proof field and is erased. No step count or result
is extracted from a termination certificate. The sole computational
branch in the driver is the instruction selected by the current control.
-/

namespace KSum.BT.One

namespace Program

def follows (p : Program) (y x : p.State) : Prop := p.next x = some y

structure Live (p : Program) where
  state : p.State
  safe : Acc p.follows state

def toNext (p : Program) (y x : Live p) := p.follows y.state x.state

theorem downward (p : Program) : WellFounded p.toNext := by
  refine WellFounded.intro ?_
  rintro ⟨x, ax⟩
  induction ax with
  | intro a _ ih =>
    refine Acc.intro _ ?_
    intro y h
    exact ih y.state h

instance (p : Program) : WellFoundedRelation p.Live := ⟨p.toNext, p.downward⟩

def finish (p : Program) (s : Live p) : p.State :=
  match eq : p.next s.state with
  | none => s.state
  | some t => p.finish ⟨t, s.safe.inv eq⟩
termination_by s
decreasing_by exact eq

def Halts (p : Program) (x : W) : Prop := Acc p.follows (p.start x)

def execute (p : Program) (x : W) (h : p.Halts x) : W :=
  (p.finish ⟨p.start x, h⟩).2.main

end Program

namespace Steps
variable {p : Program} {s t : p.State} {n : ℕ}

theorem access (h : Steps p s t n) (halt : p.next t = none) : Acc p.follows s := by
  induction h with
  | zero =>
    refine Acc.intro _ ?_
    intro y e
    unfold Program.follows at e
    rw [halt] at e
    contradiction
  | cons step _ ih =>
    refine Acc.intro _ ?_
    intro y e
    obtain rfl := Option.some.inj (step.symm.trans e)
    exact ih halt

theorem finish (h : Steps p s t n) (halt : p.next t = none) (a : Acc p.follows s) :
    p.finish ⟨s,a⟩ = t := by
  induction h with
  | zero =>
    rw [Program.finish]
    split
    · rfl
    · rename_i bad
      rw [halt] at bad
      contradiction
  | cons step _ ih =>
    rw [Program.finish]
    split
    · rename_i e
      rw [step] at e
      contradiction
    · rename_i e
      obtain rfl := Option.some.inj (step.symm.trans e)
      exact ih halt _

end Steps

namespace Runs
variable {p : Program} {x y : W} {n : ℕ}

theorem halts (h : Runs p x y n) : p.Halts x := by
  obtain ⟨_, _, _, path, halt⟩ := h
  exact path.access halt

theorem execute (h : Runs p x y n) (a : p.Halts x) : p.execute x a = y := by
  obtain ⟨_, _, _, path, halt⟩ := h
  exact congrArg (fun s : p.State => s.2.main) (path.finish halt a)

end Runs
end KSum.BT.One

/-!
# Soundness of the binary word calculus on a fixed stack machine

Every derivation gives one static table and one degree, chosen before
the input. Its transition count includes all tests, transfers, command
jumps, duplication, escaping and scratch-stack cleanup. All four stacks
have an explicit operational semantics with a three-way top observation.
-/

namespace KSum.BT.One

/-- Uniform execution with preservation of every possible saved suffix. -/
def Built (Γ : World) (f : Γ.I → W) : Prop :=
  ∃ p : Cmd, ∃ m, Fits Γ m ∧ ∀ i, Tracks p (Γ.x i) (f i) (m i)

namespace Built

variable {Γ : World} {f g : Γ.I → W}

theorem short (h : Built Γ f) : Short Γ f := by
  obtain ⟨_, _, hm, run⟩ := h
  exact (Γ.space.add hm).mono fun i => (run i).length

theorem uniform (h : Built Γ f) :
    ∃ p : Cmd, ∃ d : ℕ, ∀ i, Tracks p (Γ.x i) (f i) ((Γ.n i + 2)^d) := by
  obtain ⟨p, _, ⟨d, len⟩, run⟩ := h
  exact ⟨p, d, fun i => (run i).mono (len i)⟩

theorem post (h : Built Γ f) (q : Cmd) {m : Γ.I → ℕ} (hm : Fits Γ m)
    (action : ∀ i, Tracks q (f i) (g i) (m i)) : Built Γ g := by
  obtain ⟨p, _, hp, run⟩ := h
  exact ⟨.seq p q, _, (hp.add hm).plus 1, fun i => (run i).seq (action i)⟩

theorem plug {Δ : World} (h : Built Γ f) (u : Δ.I → Γ.I)
    (bound : Fits Δ (fun i => Γ.n (u i))) (view : Built Δ (fun i => Γ.x (u i))) :
    Built Δ (fun i => f (u i)) := by
  obtain ⟨p, _, hp, run⟩ := h
  exact view.post p (hp.lift u bound) (fun i => run (u i))

theorem append (a : Built Γ f) (b : Built Γ g) : Built Γ (fun i => f i ++ g i) := by
  obtain ⟨p, _, hp, run⟩ := a
  obtain ⟨q, _, hq, next⟩ := b
  exact ⟨Tracks.binary p q Bits.restore, _,
    (((Γ.space.scale 52).add (hp.scale 27)).add hq).plus 27,
    fun i => (run i).append (next i)⟩

theorem pair (a : Built Γ f) (b : Built Γ g) : Built Γ (fun i => pack (f i) (g i)) := by
  obtain ⟨p, _, hp, run⟩ := a
  obtain ⟨q, _, hq, next⟩ := b
  exact ⟨Tracks.binary p q Bits.rebuild, _,
    (((Γ.space.scale 52).add (hp.scale 27)).add hq).plus 27,
    fun i => (run i).pair (next i)⟩

theorem fork {pred : Γ.I → Prop} [DecidablePred pred]
    (cond : Built Γ (fun i => [decide (pred i)]))
    (yes : Built (Γ.restrict pred) (fun i => f i.1))
    (no : Built (Γ.restrict fun i => ¬ pred i) (fun i => f i.1)) : Built Γ f := by
  obtain ⟨c, _, hc, test⟩ := cond
  obtain ⟨a, da, left⟩ := yes.uniform
  obtain ⟨b, db, right⟩ := no.uniform
  have ha : Fits Γ (fun i => (Γ.n i + 2)^da) := (Poly.base.plus 2).pow da
  have hb : Fits Γ (fun i => (Γ.n i + 2)^db) := (Poly.base.plus 2).pow db
  refine ⟨Tracks.conditional c a b, _,
    (((Γ.space.scale 26).add hc).add (ha.add hb)).plus 16, ?_⟩
  intro i
  have check := test i
  dsimp only at check
  by_cases h : pred i
  · rw [decide_eq_true h] at check
    exact (Tracks.yes check (left ⟨i, h⟩) b).mono
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right ..) _) _)
  · rw [decide_eq_false h] at check
    exact (Tracks.no check a (right ⟨i, h⟩)).mono
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_left ..) _) _)

theorem loop (n : Γ.I → ℕ) (w : Γ.I → ℕ → W) (sn : Fits Γ n)
    (sz : Poly (fun s : Rounds Γ n => Γ.n s.1) (fun s => (w s.1 s.2).length))
    (start : Built Γ (fun i => w i 0))
    (step : Built (rounds Γ n w sz) (fun s => answer (n s.1) (w s.1) s.2)) :
    Built Γ (fun i => w i (n i)) := by
  obtain ⟨p, _, hp, init⟩ := start
  obtain ⟨q, d, body⟩ := step.uniform
  have cost : Fits Γ (fun i => (Γ.n i + 2)^d) := (Poly.base.plus 2).pow d
  refine ⟨Tracks.repeatCall p q, _, ((hp.add cost).add (sn.mul (cost.plus 3))).plus 5, ?_⟩
  intro i
  exact Tracks.loop (w i) (n i) (init i) (fun j hj => body ⟨i, ⟨j, Nat.lt_succ_of_le hj⟩⟩)

end Built

theorem Works.build {Γ : World} {f : Γ.I → W} (h : Works Γ f) : Built Γ f := by
  induction h with
  | input Γ => exact ⟨.skip, _, Poly.const 1, fun _ _ => Within.skip _⟩
  | @const Γ x =>
    exact ⟨Bits.replace x, _, ((Γ.space.scale 2).plus (2*x.length)).plus 3,
      fun i k => Bits.replace_spec (Γ.x i) x k⟩
  | plug _ u bound _ ih iv => exact ih.plug u bound iv
  | push b _ h => exact h.post _ (Poly.const 1) (fun _ => Tracks.push _ b)
  | pop _ h => exact h.post _ (Poly.const 1) (fun _ => Tracks.pop _)
  | empty _ h => exact h.post _ ((h.short.scale 2).plus 6) (fun _ => Tracks.empty _)
  | head _ h => exact h.post _ ((h.short.scale 2).plus 6) (fun _ => Tracks.head _)
  | rev _ h => exact h.post Bits.rev ((h.short.scale 15).plus 5) (fun _ k => Bits.rev_spec _ k)
  | append _ _ h k => exact h.append k
  | pair _ _ h k => exact h.pair k
  | fst _ h => exact h.post Bits.first ((h.short.scale 12).plus 7) (fun _ => Tracks.first _ _)
  | snd _ h => exact h.post Bits.second ((h.short.scale 9).plus 5) (fun _ => Tracks.second _ _)
  | branch _ _ _ c h k => exact Built.fork c h k
  | loop n w sn sz _ _ start step => exact Built.loop n w sn sz start step

/-- One finite program, one polynomial exponent, all inputs. No
transition sees the size parameter or the polynomial time bound. -/
theorem Works.sound {Γ : World} {f : Γ.I → W} (h : Works Γ f) :
    ∃ (p : Program) (d : ℕ), ∀ i, Runs p (Γ.x i) (f i) ((Γ.n i+2)^d) := by
  obtain ⟨c, d, go⟩ := h.build.uniform
  exact ⟨c.compile, d, fun i => (go i []).run⟩

/-- The same control table can be run without a cutoff or replayed to
any later observation time. At every earlier or later time the stack
contents occupy at most the input length plus the transition bound. -/
theorem Works.driver {Γ : World} {f : Γ.I → W} (h : Works Γ f) :
    ∃ (p : Program) (d : ℕ), ∀ i,
      let limit := (Γ.n i+2)^d
      Runs p (Γ.x i) (f i) limit ∧
      (∃ a : p.Halts (Γ.x i), p.execute (Γ.x i) a = f i) ∧
      (∀ t ≥ limit, p.observe t (Γ.x i) = some (f i)) ∧
      ∀ t, (p.replay t (p.start (Γ.x i))).2.volume ≤ (Γ.x i).length + limit := by
  obtain ⟨p, d, good⟩ := h.sound
  exact ⟨p, d, fun i =>
    ⟨good i, ⟨(good i).halts, (good i).execute _⟩, fun _ le => (good i).replay le,
      (good i).space⟩⟩

end KSum.BT.One
