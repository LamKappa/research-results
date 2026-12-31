import RP.SF165.Stop.Mean

/-! Backward evaluation of the actual adaptive clock. The next interval
can depend on the complete trial state. Only one- and two-point survival
inequalities are propagated. -/

namespace R65.Stop
noncomputable section
open Finset Clock
open scoped Classical

structure Flow (V X : Type) where
  fresh : X → Finset V
  step : ℕ → X → Mean X
  one : ∀ t x i,
    (step t x).eval (fun y => mark (i ∈ fresh y)) = (1-Cfg.h) * mark (i ∈ fresh x)
  two : ∀ t x i j,
    (1-Cfg.h)^2 * mark (i ∈ fresh x ∧ j ∈ fresh x) ≤
      (step t x).eval (fun y => mark (i ∈ fresh y ∧ j ∈ fresh y))

namespace Flow
variable {V X : Type} (A : Flow V X)

def run (t : ℕ) : ℕ → X → Mean X
  | 0,x => Mean.point x
  | n+1,x => (A.step t x).bind (run (t+1) n)

theorem zero (t : ℕ) (x : X) (f : X → ℚ) : (A.run t 0 x).eval f = f x := rfl

theorem next (t n : ℕ) (x : X) (f : X → ℚ) :
    (A.run t (n+1) x).eval f =
      (A.step t x).eval (fun y => (A.run (t+1) n y).eval f) := by
  rw [run]
  rfl

theorem split (t n k : ℕ) (x : X) (f : X → ℚ) :
    (A.run t (n+k) x).eval f =
      (A.run t n x).eval (fun y => (A.run (t+n) k y).eval f) := by
  induction n generalizing t x with
  | zero => rw [Nat.zero_add,zero,Nat.add_zero]
  | succ n ih =>
    rw [Nat.succ_add,next,next]
    exact (A.step t x).congr fun y => by
      rw [ih,show t+1+n = t+(n+1) by omega]

theorem last (t n : ℕ) (x : X) (f : X → ℚ) :
    (A.run t (n+1) x).eval f =
      (A.run t n x).eval (fun y => (A.step (t+n) y).eval f) := by
  rw [A.split]
  exact (A.run t n x).congr fun _ => by rw [next]; rfl

theorem alive (t n : ℕ) (x : X) (i : V) :
    (A.run t n x).eval (fun y => mark (i ∈ A.fresh y)) = z n * mark (i ∈ A.fresh x) := by
  induction n with
  | zero => rw [zero,z_start,one_mul]
  | succ n ih =>
    rw [last]
    simp only [A.one,Mean.mul,ih,z_succ]
    ring

theorem pair (t n : ℕ) (x : X) (i j : V) :
    (z n)^2 * mark (i ∈ A.fresh x ∧ j ∈ A.fresh x) ≤
      (A.run t n x).eval (fun y => mark (i ∈ A.fresh y ∧ j ∈ A.fresh y)) := by
  induction n with
  | zero => rw [zero,z_start,one_pow,one_mul]
  | succ n ih =>
    rw [last,z_succ,mul_pow,mul_comm ((z n)^2),mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans
      (((A.run t n x).mul _ _).symm.trans_le ((A.run t n x).mono (fun y => A.two _ y i j)))

theorem alive_at {x : X} {i : V} (hi : i ∈ A.fresh x) (t n : ℕ) :
    (A.run t n x).eval (fun y => mark (i ∈ A.fresh y)) = z n := by
  rw [alive,mark_yes hi,mul_one]

theorem pair_at {x : X} {i j : V} (hi : i ∈ A.fresh x) (hj : j ∈ A.fresh x) (t n : ℕ) :
    (z n)^2 ≤ (A.run t n x).eval (fun y => mark (i ∈ A.fresh y ∧ j ∈ A.fresh y)) := by
  simpa only [mark_yes (And.intro hi hj),mul_one] using A.pair t n x i j

def alone (p : V → ℚ) (s : Finset V) (x : X) :=
  ∑ i ∈ s, p i * mark (i ∈ A.fresh x)

theorem budget (p : V → ℚ) (s : Finset V) (t n : ℕ) (x : X) :
    (A.run t n x).eval (A.alone p s) = z n * A.alone p s x := by
  unfold alone
  rw [Mean.sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Mean.mul,A.alive]
  ring

theorem all_new (p : V → ℚ) {s : Finset V} {x : X} (hs : s ⊆ A.fresh x) :
    A.alone p s x = ∑ i ∈ s, p i :=
  sum_congr rfl fun i hi => by rw [mark_yes (hs hi),mul_one]

end Flow

end
end R65.Stop
