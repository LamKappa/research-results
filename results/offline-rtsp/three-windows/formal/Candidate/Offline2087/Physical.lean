import Candidate.Optimum

/-! Original, offline, nonpreemptive service model. The library optimum is a specification,
not an input to the program. Labels may coincide. -/
namespace Offline2087
open OnlineRTSP
variable {n : Nat}

def factor : Rat := (16695661739 : Rat) / 8000000000

structure Input (n : Nat) where
  d : Data n
  r : Calendar n
  release_nn : ∀ i, 0 ≤ r i

structure Answer (n : Nat) where
  order : List (Fin n)
  actions : Path n
  endTime : Rat
  deriving DecidableEq

def readOrder (I : Input n) (xs : List (Fin n)) : Answer n :=
  ⟨xs, direct I.d I.r none 0 xs, finish I.d I.r none 0 xs⟩

def Valid (I : Input n) (a : Answer n) : Prop :=
  Feasible I.d I.r a.actions ∧ jobs a.actions = a.order ∧
  arrive I.d (start n) a.actions = ⟨none, a.endTime⟩

def optimum (I : Input n) : Rat := OPT I.d I.r
def Good (I : Input n) (a : Answer n) : Prop :=
  Valid I a ∧ 8000000000 * a.endTime ≤ 16695661739 * optimum I

theorem readOrder_valid (I : Input n) {xs : List (Fin n)} (h : Full xs) :
    Valid I (readOrder I xs) :=
  ⟨(direct_feasible I.d I.r h).1,(direct_spec I.d I.r none 0 xs).2⟩

theorem optimum_characterization (I : Input n) (c : Rat) :
    c = optimum I ↔ (∃ p, Feasible I.d I.r p ∧ elapsed I.d p = c) ∧
       ∀ p, Feasible I.d I.r p → c ≤ elapsed I.d p :=
  true_optimum I.d I.r c

theorem cost_equiv (x C : Rat) :
    8000000000 * x ≤ 16695661739 * C ↔ x ≤ factor * C := by
  unfold factor
  grind

theorem zero_data (I : Input n) (h : optimum I = 0) (i : Fin n) :
    I.r i = 0 ∧ I.d.work i = 0 ∧ I.d.dist (some i) none = 0 := by
  have a := OPT_after I.d I.r i
  change OPT I.d I.r = 0 at h
  have b := I.release_nn i
  have c := I.d.work_nonneg i
  have d := I.d.nonneg (some i) none
  grind

theorem zero_dist (I : Input n) (h : optimum I = 0) (x y : Site n) :
    I.d.dist x y = 0 := by
  have z : ∀ u, I.d.dist u none = 0 := by
    intro u
    cases u with
    | none => exact I.d.diag _
    | some v => exact (zero_data I h v).2.2
  have lo := I.d.nonneg x y
  have hi := I.d.tri x none y
  rw [I.d.symm none y,z x,z y] at hi
  grind

theorem zero_walk (I : Input n) (h : optimum I = 0) (xs : List (Fin n)) (x : Site n) :
    finish I.d I.r x 0 xs = 0 := by
  induction xs generalizing x with
  | nil => rw [finish,zero_dist I h,Rat.add_zero]
  | cons i xs ih =>
    obtain ⟨hr,hw,_⟩ := zero_data I h i
    rw [finish,zero_dist I h,hr,hw]
    have eq : max ((0:Rat)+0) 0 + 0 = 0 := by grind
    rw [eq,ih]

theorem zero_output (I : Input n) (h : optimum I = 0) (xs : List (Fin n))
    (all : Full xs) : Good I (readOrder I xs) := by
  refine ⟨readOrder_valid I all, ?_⟩
  simp [readOrder,h,zero_walk I h]

theorem empty_output (I : Input 0) : Good I (readOrder I []) := by
  apply zero_output I (empty_completion I.d I.r)
  exact List.Perm.refl []

end Offline2087
