import BOne.ColWeights

/- Adapted from Word3/ColumnBounds.lean, W1. B1 parameter and address specialization. -/

/-!
Uniform integer magnitudes for every scheduled monomial, including
zero-weight groups and non-key arguments. The bound on a corrected
read also applies to any sub-sum restricted to original key pairs.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace BOne.Bins
open Word3
open Word3.Columns hiding pick fast_left fast_right capacity columnFor retainedCells required_columnFor high size columns live live_valid Decoded decoded_of_output Large dim z digit_small p_high high_small size_power size_charge clocks areas minWord words register readProgram cost Loaded read_run need tariff
open Word3.Zero Word3.Ram Accounting

variable {d D K κ n g b j : ℕ} {x : Instance}

theorem segment_order {c : Channel} {u : Job D} (hu : u ∈ segment D c j) : u.order ≤ j := by
  obtain ⟨l,hl,ht⟩ := List.mem_flatMap.mp hu
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
  exact Nat.le_of_lt_succ (List.mem_range.mp hl)

theorem schedule_order {u : Job D} (hu : u ∈ schedule D K) : u.order ≤ 2*K := by
  rw [schedule,List.mem_append,List.mem_append] at hu
  rcases hu with h|h|h
  · exact segment_order h
  · exact (segment_order h).trans (by omega)
  · exact (segment_order h).trans (by omega)

theorem weight_bound {N : ℕ} {v f : Fin N → ℤ} (hn : N ≤ n)
    (hw : ∀ i, (f i).natAbs ≤ (n+2)^g) (c : Channel) (z : ℤ) :
    (weight v f c z).natAbs ≤ (n+2)^(g+1) := by
  cases c with
  | unit => exact Nat.one_le_pow _ _ (by omega)
  | count => exact C5.channel_bound v hn z
  | signed => exact C5.grouped_bound hn hw z

def sourceDegree (b g K : ℕ) := g+1+atomBound (2*b-1)*(2*K)
def readDegree (b g K : ℕ) := 2+(sourceDegree b g K + sourceDegree b g K)

theorem weighted_bound (hb : 0 < b) (off : ℕ) {f : ℤ → Fin 6 → ℤ}
    (hf : AtomSafe f (2*b-1)) {z : ℤ} {u : Job (d+1)} (hu : u ∈ schedule (d+1) K)
    {w : ℤ} (hw : w.natAbs ≤ (n+2)^(g+1)) :
    (w * factor f (Cell.src d b off z) u.index).natAbs ≤ (n+2)^sourceDegree b g K := by
  have h₁ := source_bound hf (C5.src_bound hb off z) hw u.index
  have h₂ := Nat.pow_le_pow_right (atomBound_pos (2*b-1)) (schedule_order hu)
  have h₃ := Nat.pow_le_pow_left (fixed (size_two n) (atomBound (2*b-1))) (2*K)
  rw [sourceDegree,Nat.pow_add,Nat.pow_mul]
  exact h₁.trans (Nat.mul_le_mul_left _ (h₂.trans h₃))

theorem left_bound (hx : Admissible x n κ g) (hb : 0 < b) (off : ℕ)
    {u : Job (d+1)} (hu : u ∈ schedule (d+1) K) (z : ℤ) :
    (left x b off u z).natAbs ≤ (n+2)^sourceDegree b g K :=
  weighted_bound (z:=z) hb off (xTerm_bound _) hu
    (weight_bound (v:=x.A) hx.lengthA hx.weightsA u.kind z)

theorem right_bound (hx : Admissible x n κ g) (hb : 0 < b) (off : ℕ)
    {u : Job (d+1)} (hu : u ∈ schedule (d+1) K) (z : ℤ) :
    (right x b off u z).natAbs ≤ (n+2)^sourceDegree b g K :=
  weighted_bound (z:=z) hb off (yTerm_bound _) hu
    (weight_bound (v:=x.B) hx.lengthB hx.weightsB u.kind z)

theorem local_bound (hx : Admissible x n κ g) (hb : 0 < b) (off : ℕ)
    {u : Job (d+1)} (hu : u ∈ schedule (d+1) K)
    {R : Finset Pair} (hr : R ⊆ pairsAll x) :
    (localValue x b off R u).natAbs ≤ (n+2)^readDegree b g K := by
  apply (Zero.sum_bound (C:=(n+2)^sourceDegree b g K * (n+2)^sourceDegree b g K) ?_).trans
  · rw [readDegree,Nat.pow_add,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (C5.pair_bound hx hr)
  intro t _
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (left_bound hx hb _ hu _) (right_bound hx hb _ hu _)

variable {p m a : ℕ} [Fact p.Prime] (kit : BOne.Setup.Rig κ p m a)

theorem corrected_eq (q : Carry.Pattern (BOne.Dims.internal κ n))
    (u : Job (BOne.Dims.internal κ n+1)) (j : Fin x.c) (E : Rank.Dig p (high p m a n)) :
    columns kit x n q u (x.C j) E =
      localValue x (BOne.Dims.base κ) (n^κ) (live kit x n q j E) u := by
  rfl

theorem corrected_bound (hx : Admissible x n κ g)
    (q : Carry.Pattern (BOne.Dims.internal κ n))
    {u : Job (BOne.Dims.internal κ n+1)} (hu : u ∈ schedule (BOne.Dims.internal κ n+1) (capacity p))
    (j : Fin x.c) (E : Rank.Dig p (high p m a n)) :
    (columns kit x n q u (x.C j) E).natAbs ≤
      (n+2)^readDegree (BOne.Dims.base κ) g (capacity p) := by
  rw [corrected_eq]
  apply local_bound hx (Nat.zero_lt_of_lt (BOne.Dims.base_ge κ)) _ hu
  exact Readback.sub x (BOne.Seed.tag kit x (BOne.Dims.outer p m a n) (BOne.Dims.base κ) (n^κ) q)
    (x.C j) (some (some E))

end BOne.Bins
