import BOne.Thresholds
import Word3.Selected

/-!
A concrete call to the polynomial row selector at B1 dimensions.
No extra W1 displacement records are used. The colour rows have two
tests of interest and a vacuous third (empty correction population).
The projection support and collision bounds precede any list decoding.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 460000
open scoped Classical
namespace BOne.Size
open Word3 Word3.Carry Word3.Rank Word3.Grouped
open Word3.Labels Word3.Accounting Word3.Cell

variable {p m s q n k B κ d w : ℕ} [Fact p.Prime] {x : Instance}

def empty (p d : ℕ) : Pattern d → Returns Unit p (d+1) 0 :=
  fun _ => ⟨∅,fun _ => 0,fun _ => 0⟩

theorem valid_empty (c : Pattern d) : (empty p d c).Valid := by
  constructor <;> simp [empty]

structure Input (x : Instance) (p m s q n k B κ d w : ℕ) : Prop where
  size : BOne.Size.Fits p m s q n
  admissible : Admissible x n κ w
  degree : 0 < κ
  base : 2 ≤ B
  prime : 4*B < p
  small : B^d ≤ 4*n^κ
  big : 4*n^κ < B^(d+1)
  many : 7*q ≤ k
  large : digitThreshold κ k ≤ n

namespace Input
variable (h : Input x p m s q n k B κ d w)
include h

omit [Fact p.Prime] in
theorem pos : 0 < k := by have := h.size.pos; have := h.many;omega

/-- Bound all three kinds of lists by actual counts of distinct keys.
This assertion concerns the plan before the colour rows are chosen. -/
theorem buckets (c : Pattern d) (u : Dig p (high m s) × Dig p (middle m s)) :
    let D := signedData p x B (n^κ) c
    let P := D.middle k (high m s) (middle m s)
    (fiber D.left (P.full ∘ D.x) u).card ≤ p^k ∧
    (fiber D.right (P.full ∘ D.y) u).card ≤ p^k ∧
    (fiber D.target (P.full ∘ D.z) u).card ≤ p^k := by
  intro D P
  have small := h.size.middle_score h.many h.degree h.base h.small h.large
  obtain ⟨ha,hb,hc⟩ := middle_buckets h.admissible
    (by have := h.base;omega : 0 < B) (by have := h.prime;omega : B < p)
    h.big h.pos (high m s) (middle m s) c u
  have cut (l : ℕ) (hc : (l-p^k)^k * p^((high m s+middle m s)*k) ≤
      8^(high m s+middle m s)*p^(high m s+middle m s)*initialB n (d+1) k) :
      l ≤ p^k := by
    by_contra! hn
    have hp : 1 ≤ (l-p^k)^k := Nat.one_le_pow _ _ (Nat.sub_pos_of_lt hn)
    exact not_le_of_gt (hc.trans_lt small) (Nat.le_mul_of_pos_left _ hp)
  exact ⟨cut _ ha,cut _ hb,cut _ hc⟩

theorem zero (c : Pattern d) :
    (signedData p x B (n^κ) c).cert
      (selectedPlan p x B (n^κ) k (high m s) (middle m s) (rest m s) (empty p d) c) k = 0 :=
  selected_zero h.admissible (by have := h.base;omega) (by have := h.prime;omega)
    h.big h.pos valid_empty
    (h.size.threshold (by have := h.many;omega) h.degree h.base h.small h.large) c

theorem support (c : Pattern d) (j : Fin x.c) (u : Dig p (high m s)) :
    let T := selectedTags p x B (n^κ) k (high m s) (middle m s) (rest m s) (empty p d) c
    ((live x T (x.C j) u).image fun r => Word3.Zero.residues p
      (err B (n^κ) (x.C j) c r)).card ≤ 2*p^k :=
  live_support x B (n^κ) c (x.C j) _ u (key_mem _ j) (h.zero c)

theorem deleted (c : Pattern d) :
    let T := selectedTags p x B (n^κ) k (high m s) (middle m s) (rest m s) (empty p d) c
    (losses (keys x.A) T.left + losses (keys x.B) T.right) *
      p^(high m s+(middle m s+rest m s)) ≤ 8^(high m s+(middle m s+rest m s)) * (2*n^2) :=
  selected_collisions h.admissible (by have := h.base;omega) (by have := h.prime;omega)
    h.big h.pos _ _ _ valid_empty c

end Input
end BOne.Size
