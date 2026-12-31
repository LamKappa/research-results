import BOne.Assignment
import BOne.DistinctRead
import BOne.Symmetry

/-! The reduction uses one common exponent, size parameter and design for
every invocation, including the unfiltered one. A single pair of words
per target suffices for the mathematical witness accumulator. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
noncomputable section
namespace BOne.Single
open Word3
variable {n κ w : ℕ} (x : Single)
abbrev Cursor (x : Single) := x.Pos → ℤ × ℤ

def next (acc : x.Cursor) (u : Job n) (y : Ram.Store) : x.Cursor :=
  fun k => if usable u k ∧ y (4*k.val) ≠ 0 then (y (4*k.val+2),y (4*k.val+3)) else acc k

def loop (f : Job n → Ram.Store) (L : List (Job n)) :=
  L.reverse.foldl (fun acc u => x.next acc u (f u)) (fun _ => (0,0))

theorem loop_correct (f : Job n → Ram.Store) (k : x.Pos) :
    x.loop f (jobs n) k = x.takePair f k := by
  unfold takePair
  generalize jobs n = L
  induction L with
  | nil => rfl
  | cons u L ih =>
    have h : x.loop f (u::L) = x.next (x.loop f L) u (f u) := by
      simp only [loop,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [h,next]
    by_cases e : usable u k ∧ f u (4*k.val) ≠ 0
    · rw [ite_eq_left e,List.find?_cons_of_pos (show x.accepts f k u from decide_eq_true e)]
    · rw [ite_eq_right e,List.find?_cons_of_neg (show ¬ x.accepts f k u from
        fun q => e (of_decide_eq_true q))]
      exact ih

def combine (base : Ram.Store) (f : Job n → Ram.Store) :=
  AnswerVector.serialize x.input fun k =>
    ⟨x.correction k (fun _ => 1) (fun _ => 1) (base (4*k.val)),
      x.correction k x.f x.g (base (4*k.val+1)),(x.loop f (jobs n) k).1,(x.loop f (jobs n) k).2⟩

theorem widen (hx : Admissible x.input n κ w) : Admissible x.input (n+2) (κ+3) w := by
  have le : x.len ≤ n+2 := hx.lengthA.trans (Nat.le_add_right _ _)
  have hv : n^κ ≤ (n+2)^(κ+3) := (Nat.pow_le_pow_left (Nat.le_add_right n 2) κ).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have hw := Nat.pow_le_pow_left (Nat.le_add_right (n+2) 2) w
  exact ⟨le,le,le,fun i => (hx.valuesA i).trans hv,fun i => (hx.valuesB i).trans hv,
    fun i => (hx.valuesC i).trans hv,fun i => (hx.weightsA i).trans hw,
    fun i => (hx.weightsB i).trans hw⟩

def single (n : ℕ) (solve : Instance → Ram.Store) :=
  x.combine (solve x.input) (fun u : Job n => solve (x.paint u))

theorem with_fixed (hx : Admissible x.input n κ w)
    (f : Instance → Ram.Store) (h : ∀ y, Admissible y (n+2) (κ+3) w → y.Rows (f y)) :
    x.answers (x.single n f) := by
  unfold single combine
  simp only [loop_correct]
  exact x.readback (fun u : Job n => f (x.paint u)) (fun u => h _ (x.admissible hx u))
    hx.lengthA (h _ (x.widen hx))

open Size
variable {p m J b : ℕ} [Fact p.Prime] {T : Parameters (κ+3) p m J b}

theorem planned (A : Plan T) (hn : A.start ≤ n+2) (hx : Admissible x.input n κ w) :
    x.answers (x.single n (A.runValues (n+2))) :=
  x.with_fixed hx _ fun _ hy => (A.values hn hy).2.1

theorem no_rank_required (κ : ℕ) :
    ∃ p : ℕ, ∃ _hp : Fact p.Prime, ∃ m : ℕ, ∃ T : Parameters (κ+3) p m flagSize truncation,
    ∀ n : ℕ, Parameters.cutoff (κ+3) p m 1 ≤ n+2 →
    ∀ w (x : Single), Admissible x.input n κ w →
      x.answers (x.single n (T.directResult 1 (n+2))) := by
  obtain ⟨p,hp,m,T,h⟩ := all_large_lists (κ+3) (by omega)
  exact ⟨p,hp,m,T,fun n hn w x hx => x.with_fixed hx _ (h 1 (by decide) _ hn w)⟩

end BOne.Single
