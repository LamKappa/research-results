import Word3.Machine

/-! The executable part must receive only five padded arrays and four
length words. The mathematical sums below specify its output only. -/
namespace Word3
open Ram

structure Instance where
  a : Nat
  b : Nat
  c : Nat
  A : Fin a → Int
  B : Fin b → Int
  C : Fin c → Int
  f : Fin a → Int
  g : Fin b → Int

structure Admissible (x : Instance) (n κ h : Nat) : Prop where
  lengthA : x.a ≤ n
  lengthB : x.b ≤ n
  lengthC : x.c ≤ n
  valuesA : ∀ i, (x.A i).natAbs ≤ n ^ κ
  valuesB : ∀ j, (x.B j).natAbs ≤ n ^ κ
  valuesC : ∀ k, (x.C k).natAbs ≤ n ^ κ
  weightsA : ∀ i, (x.f i).natAbs ≤ (n+2) ^ h
  weightsB : ∀ j, (x.g j).natAbs ≤ (n+2) ^ h

namespace Instance
def pad {d : Nat} (v : Fin d → Int) (i : Nat) : Int :=
  if hi : i < d then v ⟨i,hi⟩ else 0

def tape (x : Instance) (n : Nat) : Store
  | 0 => n
  | 1 => x.a
  | 2 => x.b
  | 3 => x.c
  | i+4 => if i < n then pad x.A i
      else if i < 2*n then pad x.f (i-n)
      else if i < 3*n then pad x.B (i-2*n)
      else if i < 4*n then pad x.g (i-3*n)
      else pad x.C (i-4*n)

def pairs (x : Instance) (k : Fin x.c) : List (Fin x.a × Fin x.b) :=
  ((List.finRange x.a).flatMap fun i => (List.finRange x.b).map (Prod.mk i)).filter
    fun (i,j) => x.A i + x.B j == x.C k

def weighted (x : Instance) (k : Fin x.c) : Int :=
  ((x.pairs k).map fun (i,j) => x.f i * x.g j).sum

/-- Four consecutive words per original position. A successful
witness uses one-based original indices. Zero in either index is
reserved for the empty answer. -/
def Answers (x : Instance) (out : Store) : Prop :=
  ∀ k : Fin x.c,
    out (4*k.val) = ((x.pairs k).length : Int) ∧
    out (4*k.val+1) = x.weighted k ∧
    (if x.pairs k = [] then out (4*k.val+2) = 0 ∧ out (4*k.val+3) = 0
     else ∃ i : Fin x.a, ∃ j : Fin x.b, x.A i + x.B j = x.C k ∧
       out (4*k.val+2) = (i.val : Int)+1 ∧ out (4*k.val+3) = (j.val : Int)+1)

theorem mem_pairs (x : Instance) (k : Fin x.c) (i : Fin x.a) (j : Fin x.b) :
    (i,j) ∈ x.pairs k ↔ x.A i + x.B j = x.C k := by
  simp [pairs]

theorem empty_iff (x : Instance) (k : Fin x.c) :
    x.pairs k = [] ↔ ¬ ∃ i j, x.A i + x.B j = x.C k := by
  constructor
  · rintro he ⟨i,j,h⟩
    have m := (mem_pairs x k i j).mpr h
    simp [he] at m
  · intro h
    cases e : x.pairs k with
    | nil => rfl
    | cons p ps =>
      obtain ⟨i,j⟩ := p
      exact (h ⟨i,j,(mem_pairs x k i j).mp (by simp [e])⟩).elim

theorem Answers.flag {x : Instance} {out : Store} (ha : Answers x out) (k : Fin x.c) :
    out (4*k.val) = 0 ↔ ¬ ∃ i j, x.A i + x.B j = x.C k := by
  rw [(ha k).1, ← empty_iff]
  simp

theorem Answers.index {x : Instance} {out : Store} (ha : Answers x out) (k : Fin x.c)
    (yes : ∃ i j, x.A i + x.B j = x.C k) :
    ∃ i j, x.A i + x.B j = x.C k ∧
       out (4*k.val+2) = (i.val : Int)+1 ∧ out (4*k.val+3) = (j.val : Int)+1 := by
  have hn : x.pairs k ≠ [] := fun h => (empty_iff x k).mp h yes
  simpa only [hn, ↓reduceIte] using (ha k).2.2

end Instance

def inputWords (n : Nat) := 4 + 5*n
def zero : Store := fun _ => 0

/-- Fixed word coefficient d. A magnitude needs at most
d · ⌈log₂(n+2)⌉ + 1 bits, with one further sign bit. -/
def limit (n d : Nat) := (n+2)^d

/-- Charge also for loading all padded input words and reading all
answers out. Answers are read from reserved writable RAM. An initial zero may remain untouched.
The machine starts with zeroed workspace, which is also charged. -/
def total (n s t : Nat) := t + 16 * (inputWords n + s + 4*n + 1)

structure Completion (code : Code) (n d : Nat) (x : Instance)
    (out : Store) (s t : Nat) : Prop where
  program : code.size ≤ limit n d
  workspace : s ≤ limit n d
  inrange : inputWords n ≤ limit n d
  short : Fits (limit n d) (x.tape n)
  executed : Run (x.tape n) (inputWords n) s (limit n d) code zero out t
  allocated : 4*x.c ≤ s
  correct : x.Answers out

theorem Completion.deterministic {code : Code} {n d d' : Nat} {x : Instance}
    {out out' : Store} {s s' t t' : Nat}
    (p : Completion code n d x out s t) (q : Completion code n d' x out' s' t') :
    out = out' ∧ t = t' := p.executed.unique q.executed

/-- Exact rational exponents, with simultaneous resource bounds on the
execution that returns the written answers. There is one finite code
tree for each pair of fixed input constants. -/
def Solves (code : Code) (κ h d C : Nat) : Prop :=
  ∀ n (x : Instance), Admissible x n κ h →
    ∃ out s t, Completion code n d x out s t ∧
      total n s t ^ 10000 ≤ C * (n+2)^18357 ∧ s^1000 ≤ C * (n+2)^1663

/-- Top-level contract, proved in Word3.AllTargets. The instruction semantics are independent of this proposition. -/
def AllTargetsWordRAM : Prop :=
  ∀ κ h : Nat, 0 < κ → ∃ (code : Code) (d C : Nat), 0 < d ∧ 0 < C ∧ Solves code κ h d C

end Word3
