import Std

/-! A deterministic short-word RAM with a separate read-only input line.
The computation has no access to its resource bounds. -/
namespace Word3.Ram

abbrev Store := Nat → Int

def set (m : Store) (i : Nat) (v : Int) : Store :=
  fun j => if j = i then v else m j

@[simp] theorem set_same (m : Store) (i : Nat) (v : Int) : set m i v i = v := by
  simp [set]

theorem set_ne {i j : Nat} (m : Store) (v : Int) (h : j ≠ i) :
    set m i v j = m j := by simp [set, h]

inductive Op where
  | add | sub | mul | div | mod | lt | eq

def Op.eval : Op → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => if y = 0 then 0 else x / y
  | .mod, x, y => if y = 0 then 0 else x % y
  | .lt, x, y => if x < y then 1 else 0
  | .eq, x, y => if x = y then 1 else 0

inductive Instr where
  | const (dst : Nat) (z : Int)
  | copy (dst src : Nat)
  | input (dst addr : Nat)
  | load (dst addr : Nat)
  | store (addr src : Nat)
  | bin (dst : Nat) (op : Op) (x y : Nat)

def Instr.dest (m : Store) : Instr → Nat
  | .store i _ => (m i).toNat
  | .const d _ | .copy d _ | .input d _ | .load d _ | .bin d _ _ _ => d

def Instr.value (input m : Store) : Instr → Int
  | .const _ z => z
  | .copy _ i | .store _ i => m i
  | .input _ i => input (m i).toNat
  | .load _ i => m (m i).toNat
  | .bin _ op i j => op.eval (m i) (m j)

def Instr.step (a : Instr) (input m : Store) : Store :=
  set m (a.dest m) (a.value input m)

def Instr.access (s r : Nat) (m : Store) : Instr → Prop
  | .const d _ => d < s
  | .copy d i => d < s ∧ i < s
  | .input d i => d < s ∧ i < s ∧ 0 ≤ m i ∧ (m i).toNat < r
  | .load d i => d < s ∧ i < s ∧ 0 ≤ m i ∧ (m i).toNat < s
  | .store i j => i < s ∧ j < s ∧ 0 ≤ m i ∧ (m i).toNat < s
  | .bin d _ i j => d < s ∧ i < s ∧ j < s

inductive Code where
  | skip
  | atom (a : Instr)
  | seq (first last : Code)
  | test (i : Nat) (zero nonzero : Code)
  | loop (i : Nat) (body : Code)

def Instr.size : Instr → Nat
  | .const d z => d + z.natAbs + 2
  | .copy d i | .input d i | .load d i | .store d i => d + i + 2
  | .bin d _ i j => d + i + j + 8

/-- An upper bound on the number of code addresses and magnitude of
each literal, which is independent of the input. -/
def Code.size : Code → Nat
  | .skip => 1
  | .atom a => a.size + 1
  | .seq a b => a.size + b.size + 1
  | .test i a b => i + a.size + b.size + 2
  | .loop i a => i + a.size + 3

def Fits (limit : Nat) (m : Store) : Prop := ∀ i, (m i).natAbs ≤ limit

/-- s is a high-water limit, r the input length, w the magnitude bound.
None occurs in an update. Fixed charges cover move, index, sign,
division-by-zero, ALU, read, write, branch and jump. -/
inductive Run (input : Store) (r s w : Nat) : Code → Store → Store → Nat → Prop
  | skip {m} : Run input r s w .skip m m 1
  | atom {m a} (addresses : Instr.access s r m a)
      (word : (Instr.value input m a).natAbs ≤ w) :
      Run input r s w (.atom a) m (a.step input m) 16
  | seq {a b m x y t u} (p : Run input r s w a m x t) (q : Run input r s w b x y u) :
      Run input r s w (.seq a b) m y (t + u + 1)
  | test {i a b m x t} (slot : i < s)
      (p : Run input r s w (if m i = 0 then a else b) m x t) :
      Run input r s w (.test i a b) m x (t + 3)
  | stop {i a m} (slot : i < s) (done : m i = 0) :
      Run input r s w (.loop i a) m m 3
  | next {i a m x y t u} (slot : i < s) (more : m i ≠ 0)
      (p : Run input r s w a m x t) (q : Run input r s w (.loop i a) x y u) :
      Run input r s w (.loop i a) m y (t + u + 4)

variable {I : Store} {r s w : Nat} {a : Code} {m x y : Store} {t u : Nat}

theorem Run.safe (h : Run I r s w a m x t) (start : Fits w m) : Fits w x := by
  induction h with
  | atom _ good =>
    intro i
    unfold Instr.step set
    split
    · exact good
    · exact start _
  | seq _ _ ih jh | next _ _ _ _ ih jh => exact jh (ih start)
  | test _ _ ih => exact ih start
  | stop | skip => exact start

theorem Instr.bound {a : Instr} (addr : Instr.access s r m a) : a.dest m < s := by
  cases a <;> simp only [Instr.access, Instr.dest] at * <;> omega

theorem Run.outside (h : Run I r s w a m x t) {i : Nat} (hi : s ≤ i) : x i = m i := by
  induction h with
  | atom addr _ => exact set_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Instr.bound addr) hi))
  | seq _ _ ih jh | next _ _ _ _ ih jh => exact jh.trans ih
  | test _ _ ih => exact ih
  | stop | skip => rfl

/-- Even bounds supplied by a proof cannot select an output or the clock. -/
theorem Run.unique (h : Run I r s w a m x t) {r' s' w' : Nat}
    (k : Run I r' s' w' a m y u) : x = y ∧ t = u := by
  induction h generalizing y u with
  | skip => cases k; exact ⟨rfl,rfl⟩
  | atom => cases k; exact ⟨rfl,rfl⟩
  | seq _ _ ih jh =>
    cases k with
    | seq p q =>
      obtain ⟨rfl,rfl⟩ := ih p
      obtain ⟨rfl,rfl⟩ := jh q
      exact ⟨rfl,rfl⟩
  | test _ _ ih =>
    cases k with
    | test _ p =>
      obtain ⟨rfl,rfl⟩ := ih p
      exact ⟨rfl,rfl⟩
  | stop _ done =>
    cases k with
    | stop => exact ⟨rfl,rfl⟩
    | next _ more => exact (more done).elim
  | next _ more _ _ ih jh =>
    cases k with
    | stop _ done => exact (more done).elim
    | next _ _ p q =>
      obtain ⟨rfl,rfl⟩ := ih p
      obtain ⟨rfl,rfl⟩ := jh q
      exact ⟨rfl,rfl⟩

end Word3.Ram
