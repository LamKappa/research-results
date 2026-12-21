import Word3.PortKeys
import Word3.RawFields
import Word3.LinkDirect

/-! Compute the merge level by short operations, even when the
direct group is empty or the quotient is zero. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Panel
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {κ p m k : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

theorem selected_eq (b y t : ℕ) (ht : 0 < t) :
    (Rank.chosenLevel b y t).val = min b (Nat.log 2 (y*2^b/t)) := by
  let a := y*2^b/t
  let j := Rank.chosenLevel b y t
  have test (d : ℕ) : d ∈ Rank.levels b y t ↔ d=0 ∨ d ≤ b ∧ 2^d ≤ a := by
    simp [Rank.levels,a,Nat.le_div_iff_mul_le ht]
  have h : j.val ∈ Rank.levels b y t := Finset.max'_mem _ (Rank.levels_nonempty b y t)
  change j.val = min b (Nat.log 2 a)
  apply le_antisymm
  · rcases (test j.val).mp h with h0|⟨h₁,h₂⟩
    · omega
    · have ne : a ≠ 0 := Nat.ne_of_gt ((Nat.pow_pos (by decide : 0 < (2:ℕ))).trans_le h₂)
      exact le_min h₁ ((Nat.le_log_iff_pow_le (by decide : 1< (2:ℕ)) ne).mpr h₂)
  · apply Finset.le_max' (Rank.levels b y t)
    rw [test]
    by_cases ha : a=0
    · left; simp [ha]
    · exact Or.inr ⟨min_le_left ..,(Nat.pow_le_pow_right (by decide)
        (min_le_right ..)).trans (Nat.pow_log_le_self _ ha)⟩

theorem select_width {a e : X → ℕ} (ha : Width C a) (he : Width C e) :
    Width C (fun x => (selected p m (a x) (e x)).val) := by
  have d := ha.bitsPer (p:=p) (m:=m)
  have y := ha.left (Scale.tailRows p m)
  have r := (he.capacity p).mul (d.capacity 2)
  constructor
  · apply (d.read.min ((r.div (y.capacity p)).log (by decide : 2 ≤ 2))).change
    exact fun _ => (selected_eq _ _ _ (Nat.pow_pos (NeZero.pos p))).symm
  · exact d.short.of_le fun _ => Nat.le_of_lt_succ (selected _ _ _ _).isLt

end Word3.Panel
