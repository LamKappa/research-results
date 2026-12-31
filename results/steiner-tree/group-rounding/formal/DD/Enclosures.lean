import DD.Moments
namespace DD.Price
open Clock
noncomputable section
theorem enclose {a lo hi : ℝ} (n d : ℕ) (dpos : d ≠ 0) (e : d*a = (n:ℝ))
    (u : 0 ≤ lo) (v : 0 ≤ hi) (l : lo^d ≤ s^n) (h : s^n ≤ hi^d) :
    lo ≤ decay a cut ∧ decay a cut ≤ hi := by
  have m := decay_pos a cut
  constructor
  · rw [← pow_le_pow_iff_left₀ u m.le dpos,power e];exact l
  · rw [← pow_le_pow_iff_left₀ m.le v dpos,power e];exact h

theorem d1x1 : decay 1 cut = s ^ 1 := by
  simpa only [Nat.cast_one,p_cut] using decay_nat 1 cut

theorem d33x25 : (19585179/200000000) ≤ decay (33/25) cut ∧ decay (33/25) cut ≤ (979258951/10000000000) := by
  apply enclose 33 25 <;> norm_num [s]

theorem d34x25 : (912680323/10000000000) ≤ decay (34/25) cut ∧ decay (34/25) cut ≤ (228170081/2500000000) := by
  apply enclose 34 25 <;> norm_num [s]

theorem d69x50 : (881108227/10000000000) ≤ decay (69/50) cut ∧ decay (69/50) cut ≤ (220277057/2500000000) := by
  apply enclose 69 50 <;> norm_num [s]

theorem d7x5 : (106328537/1250000000) ≤ decay (7/5) cut ∧ decay (7/5) cut ≤ (850628297/10000000000) := by
  apply enclose 7 5 <;> norm_num [s]

theorem d37x25 : (369446967/5000000000) ≤ decay (37/25) cut ∧ decay (37/25) cut ≤ (147778787/2000000000) := by
  apply enclose 37 25 <;> norm_num [s]

theorem d77x50 : (332417449/5000000000) ≤ decay (77/50) cut ∧ decay (77/50) cut ≤ (664834899/10000000000) := by
  apply enclose 77 50 <;> norm_num [s]

theorem d8x5 : (598198769/10000000000) ≤ decay (8/5) cut ∧ decay (8/5) cut ≤ (59819877/1000000000) := by
  apply enclose 8 5 <;> norm_num [s]

theorem d33x20 : (109559977/2000000000) ≤ decay (33/20) cut ∧ decay (33/20) cut ≤ (273899943/5000000000) := by
  apply enclose 33 20 <;> norm_num [s]

theorem d7x4 : (229691427/5000000000) ≤ decay (7/4) cut ∧ decay (7/4) cut ≤ (91876571/2000000000) := by
  apply enclose 7 4 <;> norm_num [s]

theorem d2x1 : decay 2 cut = s ^ 2 := by
  simpa only [Nat.cast_ofNat,p_cut] using decay_nat 2 cut

theorem d58x25 : (168432539/10000000000) ≤ decay (58/25) cut ∧ decay (58/25) cut ≤ (8421627/500000000) := by
  apply enclose 58 25 <;> norm_num [s]

theorem d59x25 : (31396203/2000000000) ≤ decay (59/25) cut ∧ decay (59/25) cut ≤ (19622627/1250000000) := by
  apply enclose 59 25 <;> norm_num [s]

theorem d12x5 : (146308067/10000000000) ≤ decay (12/5) cut ∧ decay (12/5) cut ≤ (36577017/2500000000) := by
  apply enclose 12 5 <;> norm_num [s]

theorem d62x25 : (31772439/2500000000) ≤ decay (62/25) cut ∧ decay (62/25) cut ≤ (127089757/10000000000) := by
  apply enclose 62 25 <;> norm_num [s]

theorem d5x2 : (479271/39062500) ≤ decay (5/2) cut ∧ decay (5/2) cut ≤ (122693377/10000000000) := by
  apply enclose 5 2 <;> norm_num [s]

theorem d127x50 : (57175801/5000000000) ≤ decay (127/50) cut ∧ decay (127/50) cut ≤ (114351603/10000000000) := by
  apply enclose 127 50 <;> norm_num [s]

theorem d13x5 : (25722547/2500000000) ≤ decay (13/5) cut ∧ decay (13/5) cut ≤ (102890189/10000000000) := by
  apply enclose 13 5 <;> norm_num [s]

theorem d3x1 : decay 3 cut = s ^ 3 := by
  simpa only [Nat.cast_ofNat,p_cut] using decay_nat 3 cut

theorem d17x5 : (25164987/10000000000) ≤ decay (17/5) cut ∧ decay (17/5) cut ≤ (6291247/2500000000) := by
  apply enclose 17 5 <;> norm_num [s]

theorem d18x5 : (2212139/1250000000) ≤ decay (18/5) cut ∧ decay (18/5) cut ≤ (17697113/10000000000) := by
  apply enclose 18 5 <;> norm_num [s]

theorem d4x1 : decay 4 cut = s ^ 4 := by
  simpa only [Nat.cast_ofNat,p_cut] using decay_nat 4 cut

theorem d5x1 : decay 5 cut = s ^ 5 := by
  simpa only [Nat.cast_ofNat,p_cut] using decay_nat 5 cut

theorem d6x1 : decay 6 cut = s ^ 6 := by
  simpa only [Nat.cast_ofNat,p_cut] using decay_nat 6 cut

theorem d7x1 : decay 7 cut = s ^ 7 := by
  simpa only [Nat.cast_ofNat,p_cut] using decay_nat 7 cut

theorem d8x1 : decay 8 cut = s ^ 8 := by
  simpa only [Nat.cast_ofNat,p_cut] using decay_nat 8 cut

end
end DD.Price
