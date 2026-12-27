import Candidate.Offline2087.SlopeSigns
import Candidate.Offline2087.Events

namespace Offline2087.Parametric
open OnlineRTSP
abbrev Test (A : Type) := A × Rat
variable {A : Type} {t : Rat}

inductive Events (t : Rat) : List (Test A) → List (Test A) → List (Test A) → Prop
  | nil : Events t [] [] []
  | push (i : A) (x y : Rat) {a b c : List (Test A)} (rest : Events t a b c) :
    Events t ((i,x)::a) ((i,y)::b) ((i,blend t x y)::c)

theorem Events.append {a b c d e f : List (Test A)}
    (h : Events t a b c) (p : Events t d e f) : Events t (a++d) (b++e) (c++f) := by
  induction h with
  | nil => exact p
  | push i x y _ ih => exact .push i x y ih

theorem Events.walk {B : Type} (l : List B) (tag : B → A) (x y z : B → Rat)
    (h : ∀ i, z i=blend t (x i) (y i)) :
    Events t (l.map (fun i => (tag i,x i))) (l.map (fun i => (tag i,y i)))
      (l.map (fun i => (tag i,z i))) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,h]
    exact .push _ _ _ ih

def paired (t : Rat) (a b c : Test A) :=
  a.1=c.1 ∧ b.1=c.1 ∧ c.2=blend t a.2 b.2
def compareNext (x y : Test A) := if x.2≤y.2 then x else y

/-- The recorded affine quantity is the incumbent delay minus the
challenger delay. A zero difference keeps the earlier event. -/
def differences (a : Test A) : List (Test A) → List Rat
  | [] => []
  | x::l => (a.2-x.2)::differences (compareNext a x) l

def tournament : List (Test A) → List Rat
  | [] => []
  | x::l => differences x l

theorem differences_len (a : Test A) (l : List (Test A)) :
    (differences a l).length=l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp only [differences,List.length_cons,ih]
theorem tournament_len (l : List (Test A)) : (tournament l).length≤l.length := by
  cases l with
  | nil => exact Nat.le_refl _
  | cons x l => rw [tournament,differences_len,List.length_cons];omega

theorem compare_sync (u : unit t) {a b c : Test A} (h : paired t a b c) (i : A) (x y : Rat)
    (k : bit (a.2-x)=bit (b.2-y)) :
    paired t (compareNext a (i,x)) (compareNext b (i,y))
      (compareNext c (i,blend t x y)) := by
  have e := sign_determined u k
  rw [←blend_sub,←h.2.2] at e
  unfold bit at k e
  by_cases m : a.2≤x
  · have b' : b.2≤y := by grind
    have c' : c.2≤blend t x y := by grind
    simp only [compareNext,m,b',c',ite_true];exact h
  · have b' : ¬b.2≤y := by grind
    have c' : ¬c.2≤blend t x y := by grind
    simp only [compareNext,m,b',c',ite_false]
    exact ⟨rfl,rfl,rfl⟩

theorem duels (u : unit t) {a b c : Test A} (v : paired t a b c)
    {l r z : List (Test A)} (w : Events t l r z) :
    Trace t (differences a l) (differences b r) (differences c z) ∧
      (signs (differences a l)=signs (differences b r) →
       paired t (cheapest Prod.snd a l) (cheapest Prod.snd b r) (cheapest Prod.snd c z)) := by
  induction w generalizing a b c with
  | nil => exact ⟨.empty,fun _ => v⟩
  | push i x y w ih =>
    simp only [differences,cheapest]
    constructor
    · rw [v.2.2,blend_sub]
      exact .cons (fun e => (ih (compare_sync u v i x y e)).1)
    · intro e
      have p := List.cons.inj e
      exact (ih (compare_sync u v i x y p.1)).2 p.2

open Growth
theorem elected {V : Type} (u : unit t) {l r z : List (Instance.Event V)}
    (v : Events t l r z) :
    Trace t (tournament l) (tournament r) (tournament z) ∧
      (signs (tournament l)=signs (tournament r) →
        paired t (Instance.choose l) (Instance.choose r) (Instance.choose z)) := by
  cases v with
  | nil => exact ⟨.empty,fun _ => ⟨rfl,rfl,(blend_fixed t 0).symm⟩⟩
  | push i x y w => exact duels (a:=(i,x)) (b:=(i,y)) (c:=(i,blend t x y)) u ⟨rfl,rfl,rfl⟩ w
end Offline2087.Parametric
