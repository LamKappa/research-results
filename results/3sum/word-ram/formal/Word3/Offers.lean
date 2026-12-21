import Word3.Dense
import Mathlib.Algebra.Group.Basic

/-! Eliminate the two transformed equality coordinates. A direct
address names exactly one possible provider label, with no assumption
that the provider is itself a first receiver. -/
noncomputable section
namespace Word3.Offers
open Contraction Outer
open scoped Classical

variable {A B C H X S D Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype S] [Fintype D]
  [DecidableEq S] [DecidableEq D] [Fintype Y] [DecidableEq Y]
  [AddCommGroup S] [AddCommGroup D] [AddCommGroup Y]

abbrev Relation (H C A B S D : Type) := H → C → S → A → B → D → Prop

def tailSum (x y : Y → ℤ) (w : Y) : ℤ :=
  ∑ i, ∑ j, if i+j = w then x i*y j else 0

def line (P : A → B → D → Prop) (x : A → D → Y → ℤ) (y : B → D → Y → ℤ) (w : Y) : ℤ :=
  ∑ a, ∑ b, ∑ i, ∑ j, if P a b (i+j) then tailSum (x a i) (y b j) w else 0

def component (P : Relation H C A B S D) (x : Lhs H A D Y) (y : Rhs B X D Y)
    (p : X → S) (h : H) (o : C) (q : S) (w : Y) (i : X) : ℤ :=
  line (P h o (q - p i)) (x h) (fun b => y b i) w

def batch (P : Relation H C A B S D) (x : Lhs H A D Y) (y : Rhs B X D Y)
    (p : X → S) (h : H) (o : C) (q : S) (w : Y) : ℤ :=
  ∑ i, component P x y p h o q w i

theorem tailSum_val (x y : Y → ℤ) (w : Y) :
    ordinary (· + ·) (fun u => (x u : ℚ)) (fun v => (y v : ℚ)) w = (tailSum x y w : ℚ) := by
  simp [ordinary, tailSum, apply_ite Int.cast]

omit [Fintype A] [Fintype B] in
theorem one_pair (P : Relation H C A B S D) (T : Aux H C A B S D)
    (hp : ∀ a b c d s r, T a b c d s r = if P a b s c d r then 1 else 0)
    (h : H) (o : C) (a : A) (b : B) (q v : S) (x y : D → Y → ℤ) (w : Y) :
    (∑ s, ∑ r, ∑ i, ∑ j,
      (if s+v=q ∧ i+j=r then T h o a b s r else 0) *
        ordinary (· + ·) (fun u => (x i u:ℚ)) (fun u => (y j u:ℚ)) w) =
    ↑(∑ i, ∑ j, if P h o (q-v) a b (i+j) then tailSum (x i) (y j) w else (0:ℤ)) := by
  rw [Fintype.sum_eq_single (q-v)]
  · simp only [sub_add_cancel, true_and]
    rw [Finset.sum_comm]
    simp only [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp [ite_mul, hp, tailSum_val, apply_ite Int.cast]
  · intro s hs
    have hn : s+v ≠ q := fun e => hs (eq_sub_iff_add_eq.mpr e)
    simp [hn]

theorem ordered (P : Relation H C A B S D) (T : Aux H C A B S D)
    (hp : ∀ a b c d s r, T a b c d s r = if P a b s c d r then 1 else 0)
    (x : Lhs H A D Y) (y : Rhs B X D Y) (p : X → S)
    (h : H) (o : C) (q : S) (w : Y) :
    full (· + ·) (· + ·) (· + ·) T x y p h o q w =
      (batch P x y p h o q w : ℚ) := by
  unfold full batch component line
  simp only [Fintype.sum_prod_type,term,xAt,yAt,Int.cast_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro i _
  simpa only [Int.cast_sum] using one_pair P T hp h o a b q (p i) (x h a) (y b i) w

end Word3.Offers
