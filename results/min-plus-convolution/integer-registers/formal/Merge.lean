import Diagonal

/-!
Merge the local answers of equal-width blocks on one output diagonal.
The first pass maintains a single best block. The second fixes its value
and counts ties. Neither pass requests a list of individual witnesses.
-/
namespace MinPlus.Diag

def winner (b : Nat) (v : Nat → Nat) : Nat :=
  match b with
  | 0 => 0
  | g+1 =>
    let w := winner g v
    if v w < v g then g else w

def gather (b : Nat) (v : Nat → Nat) (n : Nat → Int) (m : Nat) : Int :=
  match b with
  | 0 => 0
  | g+1 => gather g v n m + if v g = m then n g else 0

def tally (b : Nat) (v : Nat → Nat) (n : Nat → Int) : Int :=
  gather b v n (v (winner b v))

theorem winner_ok {b : Nat} (v : Nat → Nat) (hb : 0 < b) :
    winner b v < b ∧ ∀ g, g < b → v g ≤ v (winner b v) := by
  induction b with
  | zero => omega
  | succ g ih =>
    rw [winner]
    by_cases hg : g = 0
    · subst g
      simp only [winner]
      refine ⟨by simp, fun i hi => ?_⟩
      rw [show i = 0 by omega]
      simp
    obtain ⟨hw, hm⟩ := ih (by omega)
    split
    · refine ⟨by omega, fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
      · exact Nat.le_refl _
      · have := hm i hl
        omega
    · refine ⟨by omega, fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
      · omega
      · exact hm i hl

theorem gather_eq (b : Nat) (v : Nat → Nat) (n : Nat → Int) (m : Nat) :
    gather b v n m =
      ((List.range b).map (fun g => if v g = m then n g else 0)).sum := by
  induction b with
  | zero => simp [gather]
  | succ g ih =>
    rw [gather, ih, List.range_succ, List.map_append, List.sum_append]
    simp

theorem tally_eq (b : Nat) (v : Nat → Nat) (n : Nat → Int) :
    tally b v n =
      ((List.range b).map (fun g => if v g = v (winner b v) then n g else 0)).sum :=
  gather_eq b v n _

theorem gather_bounds {b w : Nat} (v : Nat → Nat) (n : Nat → Int) (m : Nat)
    (hn : ∀ g, g < b → 0 ≤ n g ∧ n g ≤ w) :
    0 ≤ gather b v n m ∧ gather b v n m ≤ ((b*w : Nat) : Int) := by
  induction b with
  | zero => simp [gather]
  | succ g ih =>
    have hw := ih (fun i hi => hn i (by omega))
    have hg := hn g (by omega)
    rw [gather, Nat.succ_mul]
    split <;> omega

def blockCount (b : Nat) (F : Nat → Nat → Nat) (p : Nat → Nat) (g : Nat) : Int :=
  ((List.range b).map fun i => if F g i = F g (p g) then (1:Int) else 0).sum

theorem flatten {b : Nat} (hb : 0 < b) (k : Nat) (f : Nat → Nat → Int) :
    ((List.range k).map fun g => ((List.range b).map (f g)).sum).sum =
      ((List.range (k*b)).map fun a => f (a/b) (a%b)).sum := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.succ_mul,
      List.range_add, List.map_append, List.sum_append, List.map_map]
    simp only [List.map_singleton, List.sum_singleton]
    apply congrArg (_ + ·)
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    simp only [Function.comp_apply, Nat.mul_comm k b, Nat.mul_add_div hb,
      Nat.div_eq_of_lt hi', Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']

theorem tally_flat {b : Nat} (F : Nat → Nat → Nat) (p : Nat → Nat)
    (hb : 0 < b) (h : ∀ g, g < b → p g < b ∧ ∀ i, i < b → F g i ≤ F g (p g)) :
    let v := fun g => F g (p g)
    tally b v (blockCount b F p) =
      ((List.range (b*b)).map fun a =>
        if F (a/b) (a%b) = v (winner b v) then (1:Int) else 0).sum := by
  intro v
  rw [tally_eq, ← flatten hb b (fun g i =>
    if F g i = v (winner b v) then (1:Int) else 0)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  have hg' := List.mem_range.mp hg
  split
  next he =>
    rw [← he]
    rfl
  next he =>
    have hl := (winner_ok v hb).2 g hg'
    have hne : ∀ i ∈ List.range b, F g i ≠ v (winner b v) := by
      intro i hi
      have hu : F g i ≤ v g := (h g hg').2 i (List.mem_range.mp hi)
      omega
    rw [List.map_congr_left (g := fun _ => (0:Int)) (fun i hi => ite_eq_right (hne i hi))]
    simp [List.map_const']

theorem flat_best {b : Nat} (F : Nat → Nat → Nat) (p : Nat → Nat)
    (hb : 0 < b) (h : ∀ g, g < b → p g < b ∧ ∀ i, i < b → F g i ≤ F g (p g)) :
    let v := fun g => F g (p g)
    let w := winner b v
    let a := w*b + p w
    a < b*b ∧ F (a/b) (a%b) = v w ∧
    ∀ j, j < b*b → F (j/b) (j%b) ≤ v w := by
  intro v w a
  obtain ⟨hw,hm⟩ := winner_ok v hb
  have hp := (h w hw).1
  have hu := Nat.mul_le_mul_right b (show w+1 ≤ b from hw)
  rw [Nat.succ_mul] at hu
  refine ⟨by unfold a; omega, ?_, fun j hj => ?_⟩
  · unfold a
    rw [Nat.mul_comm w b, Nat.mul_add_div hb, Nat.div_eq_of_lt hp,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hp]
  · have hg := (Nat.div_lt_iff_lt_mul hb).mpr hj
    exact Nat.le_trans ((h _ hg).2 _ (Nat.mod_lt _ hb)) (hm _ hg)

end MinPlus.Diag
