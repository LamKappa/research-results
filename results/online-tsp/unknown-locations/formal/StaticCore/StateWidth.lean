import StaticCore.IterateCost
namespace OnlineRTSP.Polytope

variable {I : Type} {l : List I} {r B : Rat} {T j : Nat} {a b : Ellipsoid I} {v : Vec I}

theorem axis_valid {s : Rat}
    (valid : Sized l B r T j a) (rp : 0 < r) (t : j ≤ T)
    (h : safeDirection l a.shape (axis l a.shape v s (pace l.length*r)) (pace l.length) r=true)
    {i : I} (m : i ∈ l) :
    width (axis l a.shape v s (pace l.length*r) i) ≤ 8*unitBudget l.length B r T := by
  have n := List.all_eq_true.mp h i m
  have u := of_decide_eq_true n
  have g := valid.outer i m
  apply bounded_axis rp t
  unfold axis at u;grind

theorem any_move {u : Vec I} (valid : Sized l B r T j a)
    (h : ∀ i ∈ l, width (u i) ≤ 8*unitBudget l.length B r T) :
    Sized l B r T (j+1) (advance a (pace l.length) u) := by
  have pay := pace_width l.length
  have big : width (pace l.length)+10 ≤ unitBudget l.length B r T := by
    unfold unitBudget budgetBits;omega
  have ⟨v1,v2⟩ := factor_width (pace l.length)
  constructor
  · intro i m
    exact shape_diagonal (valid.outer i m)
  · intro i m
    have q := width_mul (pace l.length) (u i)
    have p := width_sub (a.center i) (pace l.length*u i)
    have y := valid.center i m;have c := h i m
    simp only [advance,diff,scale,entryBits]
    rw [Nat.succ_mul j]
    unfold entryBits at y
    omega
  · intro i m k n
    let a1 := growth (pace l.length)
    let a2 := shrink (pace l.length)
    have w1 := width_mul a1 (a.shape i k)
    have w2 := width_mul a2 (u i)
    have w3 := width_mul (a2*u i) (u k)
    have w4 := width_sub (a1*a.shape i k) (a2*u i*u k)
    have ci := h i m;have ck := h k n
    have b := valid.shape i m k n
    unfold a1 a2 at *
    simp only [advance,adjust,entryBits]
    rw [Nat.succ_mul j]
    unfold entryBits at b
    omega

theorem next_sized (valid : Sized l B r T j a) (rp : 0 < r) (t : j ≤ T)
    (hit : cutStep l r a v=some b) : Sized l B r T (j+1) b := by
  simp only [cutStep] at hit
  split at hit
  · split at hit
    · rename_i guard
      obtain rfl := Option.some.inj hit
      exact any_move valid (fun _ m => axis_valid valid rp t guard m)
    · contradiction
  · contradiction

inductive Reached (l : List I) (r : Rat) (query : Separator I) (s : Ellipsoid I) :
    Nat → Ellipsoid I → Prop where
  | start : Reached l r query s 0 s
  | step {j : Nat} {a b : Ellipsoid I} {v : Vec I} (previous : Reached l r query s j a)
      (direction : query a.center=some v) (progress : cutStep l r a v=some b) :
      Reached l r query s (j+1) b

theorem all_sizes [DecidableEq I] (rp : 0 < r) {query : Separator I}
    (reachable : Reached l r query (initial I l.length B) j a) (time : j ≤ T) :
    Sized l B r T j a := by
  induction reachable with
  | start => exact sized_start .. 
  | step _ _ h ih => exact next_sized (ih (by omega)) rp (by omega) h

def sweepSize (n : Nat) (B r : Rat) :=
  entryBits (unitBudget n B r (loopBound n B r)) (loopBound n B r)

theorem size_monotone (k : Nat) {i j : Nat} (z : i ≤ j) :
    entryBits k i ≤ entryBits k j :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ z) _

/-- Applies both when a robust solution exists and when no point is
    feasible. In particular every failed binary query is covered. -/
theorem visited [DecidableEq I] (rp : 0 < r) {query : Separator I}
    (reachable : Reached l r query (initial I l.length B) j a)
    (time : j ≤ attempts l.length B r) :
    (∀ i ∈ l, width (a.center i) ≤ sweepSize l.length B r) ∧
    (∀ i ∈ l, ∀ k ∈ l, width (a.shape i k) ≤ sweepSize l.length B r) := by
  have s := Nat.le_trans time (loop_cap _ _ _)
  have t := all_sizes rp reachable s
  exact ⟨fun i m => Nat.le_trans (t.center i m) (size_monotone _ s),
    fun i m k n => Nat.le_trans (t.shape i m k n) (size_monotone _ s)⟩

end OnlineRTSP.Polytope
