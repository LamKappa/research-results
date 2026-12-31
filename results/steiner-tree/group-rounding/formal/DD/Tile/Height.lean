import DD.Tile.Interpolation
import DD.Tile.Begin
/-! Long-stem price allowance. A common bound of .050, looser than the
input verifier's sharp maximum, already suffices with the corrected .10. -/
namespace DD.Tile
open Price
noncomputable section

theorem atStart {k : ℕ} (hk : k < 58) : (freePrice k 0 : ℝ) ≤ 29/1000 := by
  have test : (List.range 58).all (fun i => decide (freePrice i 0 ≤ 29/1000)) := by
    decide +kernel
  have q := List.all_eq_true.mp test k (List.mem_range.mpr hk)
  have s : freePrice k 0 ≤ 29/1000 := of_decide_eq_true q
  simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr s

theorem slope_small {j : ℕ} (hj : j < 6) : (slopeQ j:ℝ) ≤ 17/1000 := by
  have test : (List.range 6).all (fun i => decide (slopeQ i ≤ 17/1000)) := by
    decide +kernel
  have s : slopeQ j ≤ 17/1000 := of_decide_eq_true (List.all_eq_true.mp test j
    (List.mem_range.mpr hj))
  simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr s

theorem noCharge {i : ℕ} (r : hingeQ i ≤ 0) (c : Line) (t q : ℝ) : fee i c t 0 q ≤ 0 :=
  mul_nonpos_of_nonpos_of_nonneg
    (by exact_mod_cast (div_nonpos_of_nonpos_of_nonneg r (by norm_num : (0:ℚ) ≤ 3)))
    (abs_nonneg _)

theorem turn_bound {j : ℕ} {q t : ℝ} (hj : j < 6) (ht : 0 ≤ t)
    (l : (low j:ℝ)*t ≤ q) (u : q ≤ (roof j:ℝ)*t) :
    Tile.turn j t 0 q ≤ 18/1000*t := by
  have p := partitions j
  have lo : (0:ℝ) ≤ low j := by exact_mod_cast p.1
  have hi : (roof j:ℝ) ≤ 7/10 := by
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr p.2.2
  have q0 := (mul_nonneg lo ht).trans l
  have qu := u.trans (mul_le_mul_of_nonneg_right hi ht)
  have h1 : slopeQ j * (q-low j*t) ≤ (12/1000:ℝ)*t := by
    refine (mul_le_mul_of_nonneg_right (slope_small hj) (sub_nonneg.mpr l)).trans ?_
    linarith [mul_nonneg lo ht]
  have h2 : fee 1 (turnLine (-1) 1) t 0 q ≤ (3/1000)*t := by
    norm_num [fee,hingeQ,readQ,hingeData,turnLine]
    rw [abs_of_nonneg (by linarith)];linarith
  have h3 : fee 4 (turnLine 5 1) t 0 q ≤ (2/1000)*t := by
    norm_num [fee,hingeQ,readQ,hingeData,turnLine]
    rw [abs_of_nonpos (by linarith)];linarith
  unfold Tile.turn
  linarith [noCharge (i:=0) (by decide +kernel) (turnLine 0 1) t q,
    noCharge (i:=2) (by decide +kernel) (turnLine 5 4) t q,
    noCharge (i:=3) (by decide +kernel) (turnLine 1 2) t q,
    noCharge (i:=5) (by decide +kernel) (turnLine 2 1) t q]

theorem long_price {k j : ℕ} {q t : ℝ} (hk : k < 58) (ht : 0 ≤ t)
    (l : (low j:ℝ)*t ≤ q) (u : q ≤ (roof j:ℝ)*t) :
    price k t 0 + (if j<6 then Tile.turn j t 0 q else 0) ≤ (1/20)*t := by
  rw [zero_price _ ht]
  have s := mul_le_mul_of_nonneg_right (atStart hk) ht
  split
  · rename_i h;linarith [turn_bound h ht l u]
  · linarith

theorem long_cherry {t : ℝ} (ht : 0 ≤ t) : m*t+cherry*t ≤ (1/20)*t := by
  norm_num [m,cherry,B,L,tau,δ,s,h]
  linarith

theorem new_slack :
    h + L + 2*Imax + 1/20 + (1/10)/2 + 2*turn' + e₃ + 1/1000 < 23/18 := by
  norm_num [h,L,Imax,turn',e₃,e,δ,δ₃,s]

end
end DD.Tile
