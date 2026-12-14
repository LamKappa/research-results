import RealT4.DetThree

/-! Worst-case end-to-end bounds. Clearing the cube root avoids a convention
for fractional powers of natural numbers. -/
noncomputable section
namespace RealT4.Schedule
open RealT4.Machine RealT4.Circuit RealT4.Scale

variable {X Y : Type} [Fmt X] [Fmt Y]

def init (p : Code (ℕ × X) Y) : Code (ℕ × X) Y :=
  .seq (.bind (.seq (.gate L) program)
    (.gate (.pair (.fst Machine.R) (.snd L)))) p

theorem init_runs {n k v : ℕ} {x : X} {y : Y} {p : Code (ℕ × X) Y}
    (h : Runs (words (H n) k) p (H n,x) y (bill (H n) v k)) :
    Runs (words (H n) (k+12)) (init p) (n,x) y (allowance n+15+bill (H n) v k) := by
  have hn : n+1 ≤ words (H n) 1 := le_trans (size_fit n) (size_short _)
  have hp : 512 ≤ words (H n) 11 := le_trans (by decide : 512 ≤ (2:ℕ)^11)
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have hc : limit n ≤ words (H n) (k+12) :=
    (w_mul hp hn).trans (words_mono _ (by omega))
  apply Runs.seq (y:=(H n,x)) (a:=allowance n+14) (b:=bill (H n) v k)
  · apply Runs.bind (y:=(H n,R n)) (a:=allowance n+3) (b:=10)
    · exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 2))
        ((schedule_runs n).widen hc) (by omega)
    · exact .gate rfl (by simp [Gate.safe]) (by simp [Gate.size])
    · omega
  · exact h.widen (words_mono _ (by omega))
  · omega

def DeterministicAt (p : Code (ℕ × X) Y) (ok : X → Y → Prop) (n : ℕ) (x : X)
    (w b : ℕ) : Prop :=
  let o := Phys.start p (n,x)
  (∃ y, ok x y ∧ Finished n w o y) ∧
    o.cost ≤ wordCap n w ∧ o.cost^3 ≤ (n+1)^5 * slack n^b

theorem det_bound {n k v : ℕ} (hv : n ≤ v) :
    7+6*n+(allowance n+15+bill (H n) v k) ≤ bill (H n) v (k+10) := by
  have ho : 200 ≤ slow (H n) 9 := le_trans (by decide : 200 ≤ (2:ℕ)^9)
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have hs : (v+1)*200 ≤ bill (H n) v 9 := Nat.mul_le_mul_left _ ho
  have h₀ := b_sum (le_refl (bill (H n) v k)) hs
  rw [show k+9+1=k+10 by omega] at h₀
  unfold allowance;omega

theorem deterministic {n k : ℕ} {x : X} {y : Y} {p : Code (ℕ × X) Y} {ok : X → Y → Prop}
    (hc : cells x ≤ 5+6*n) (hx : InputOK (words (H n) 1) x)
    (works : Runs (words (H n) k) p (H n,x) y (bill (H n) (rateD (Scale.scale n)) k))
    (correct : ok x y) :
    DeterministicAt (init p) ok n x (widthFor 2 k) (30+15*(k+11)) := by
  let v := rateD (Scale.scale n)
  have hn : n ≤ v := (size_fit n).le.trans (size_d _)
  have okn : n+1 ≤ words (H n) 1 := le_trans (size_fit n) (size_short _)
  have he := words_mono (H n) (show 1 ≤ k+12 by omega)
  have hi : InputOK (words (H n) (k+12)) (n,x) :=
    ⟨(Nat.le_succ _).trans (okn.trans he),input_mono hx he⟩
  have run := Phys.from_empty (init_runs works) hi
  let o := Phys.start (init p) (n,x)
  have ht := det_bound (k:=k) hn
  have cost : o.cost ≤ bill (H n) v (k+10) := by
    apply run.ticks.trans
    change cells (n,x) + _ ≤ _
    simp only [cells_pair,cells_nat]
    change _ + (allowance n+15+bill (H n) v k) ≤ _
    omega
  have heap : o.heap.next ≤ bill (H n) v (k+10) := by
    apply run.grow.2.1.trans
    change 0 + (cells (n,x) + (allowance n+15+bill (H n) v k)) ≤ _
    simp only [cells_pair,cells_nat];omega
  have width := (cost_address (n:=n) (k:=k+10) (m:=2) (v:=v) (rateD_short _)).trans
    (cap_mono _ (show 8*(2+1+(k+10)) ≤ widthFor 2 k by unfold widthFor;omega))
  have word := (words_bound n (k+12)).trans
    (cap_mono _ (show 8*(k+12) ≤ widthFor 2 k by unfold widthFor;omega))
  refine ⟨⟨y,correct,run.resultAt,widen_heap run.sound word,heap.trans width⟩,
    cost.trans width,worst_cube ?_⟩
  have hp : 1 ≤ v := (size_pos _).trans_le (size_d _)
  have hs : v+1 ≤ v*slow (H n) 1 := by
    have := slow_lt (H n) 1
    nlinarith
  apply cost.trans
  change (v+1)*slow (H n) (k+10) ≤ v*slow (H n) (k+11)
  rw [show k+11=1+(k+10) by omega,slow_add (H n) 1 (k+10),←mul_assoc v]
  exact Nat.mul_le_mul_right _ hs

end RealT4.Schedule

namespace RealT4.Det
open RealT4.Machine RealT4.Circuit RealT4.Scale RealT4.Schedule

/-- Full deterministic all-target, original index 3SUM. -/
theorem three_deterministic :
    ∃ w b : ℕ, ∀ n (x : Triple), Within n x →
      DeterministicAt (Schedule.init Det.program) Correct n x w b := by
  exact ⟨widthFor 2 exponent, 30+15*(exponent+11), fun _ _ h =>
    deterministic (triple_cells h) (Random.triple_small _ _) (run_three h) (replies_correct h)⟩

/-- Full single-list, pairwise distinct original positions. -/
theorem single_deterministic :
    ∃ w b : ℕ, ∀ n (l : List ℝ), l.length ≤ n →
      DeterministicAt (Schedule.init singleProgram) DistinctCorrect n l w b := by
  exact ⟨widthFor 2 singleExponent,30+15*(singleExponent+11),fun _ _ h =>
    deterministic (Random.list_cells h) (by simp) (run_single h) (one_correct (h.trans (size_fit _).le))⟩

end RealT4.Det
