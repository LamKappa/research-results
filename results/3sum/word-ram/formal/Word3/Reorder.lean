import Word3.Extra

/-! Axis placement has two layouts. In an ordinary transaction blocks
are numbered consecutively. In the finite rank calculation they have
an outer and an inner index. Coordinates are relabelled bijectively. -/
noncomputable section
namespace Word3.Reorder
open Offers Outer
open scoped Classical

variable {I J A B S H C D Y X : Type}
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype A] [Fintype B] [Fintype D] [AddCommGroup D] [Fintype X]
  [Fintype Y] [DecidableEq Y] [AddCommGroup Y] [AddCommGroup S]

def change (e : I ≃ J) {V : Type} : (J → V) ≃ (I → V) :=
  ⟨fun y i => y (e i), fun x j => x (e.symm j),
   fun y => by funext j; simp, fun x => by funext i; simp⟩

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype D] in
theorem change_plus (e : I ≃ J) (x y : J → D) :
    change e (x+y) = change e x + change e y := rfl

def first (e : I ≃ J) (x : Lhs (J → H) (J → A) (J → D) Y) :
    Lhs (I → H) (I → A) (I → D) Y :=
  fun h a i => x ((change e).symm h) ((change e).symm a) ((change e).symm i)

def second (e : I ≃ J) (y : Rhs (J → B) X (J → D) Y) :
    Rhs (I → B) X (I → D) Y :=
  fun b u i => y ((change e).symm b) u ((change e).symm i)

def parallel (I : Type) (t : Relation H C A B S D) :
    Relation (I → H) (I → C) (I → A) (I → B) (I → S) (I → D) :=
  fun h o s a b d => ∀ i, t (h i) (o i) (s i) (a i) (b i) (d i)

theorem same (e : I ≃ J) (t : Relation H C A B S D) (x : Lhs (J → H) (J → A) (J → D) Y)
    (y : Rhs (J → B) X (J → D) Y) (p : X → J → S) (h : J → H) (o : J → C)
    (q : J → S) (w : Y) :
    batch (parallel I t) (first e x) (second e y) (fun i => change e (p i))
      (change e h) (change e o) (change e q) w =
    batch (parallel J t) x y p h o q w := by
  symm
  unfold batch component line
  apply Finset.sum_congr rfl
  intro u _
  refine Fintype.sum_equiv (change e) _ _ (fun a => ?_)
  refine Fintype.sum_equiv (change e) _ _ (fun b => ?_)
  refine Fintype.sum_equiv (change e) _ _ (fun i => ?_)
  refine Fintype.sum_equiv (change e) _ _ (fun j => ?_)
  have hiff : parallel J t h o (q-p u) a b (i+j) ↔ parallel I t (change e h) (change e o)
      (change e q - change e (p u)) (change e a) (change e b) (change e i + change e j) := by
    constructor
    · exact fun hl z => hl (e z)
    · intro hl r
      obtain ⟨z,rfl⟩ := e.surjective r
      exact hl z
  simp only [first, second, Equiv.symm_apply_apply, hiff]

end Word3.Reorder
