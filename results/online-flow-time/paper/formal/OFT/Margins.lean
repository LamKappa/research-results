module

public import OFT.Sample

/-! Finite choices for every strictly smaller proposed ratio.
The old batch size is a square. The train length is chosen last. -/
@[expose] public section

noncomputable section
namespace OFT

theorem chooseRates {C D R : ℝ} (hc : 0 ≤ C) (hd : 0 < D) (h : C * D < R) :
    ∃ H q b : ℝ, D < H ∧ 0 < q ∧ q < 1 ∧ D+q*H ≤ H ∧ 1 < b ∧ C*(b*H) < R := by
  let U := D + (R-C*D)/(C+1)
  have hc' : 0 < C+1 := by linarith
  have hu : D < U := lt_add_of_pos_right _ (div_pos (sub_pos.mpr h) hc')
  have hr : C*U < R := by
    have he : (U-D)*(C+1) = R-C*D := by
      unfold U; rw [add_sub_cancel_left,div_mul_cancel₀ _ hc'.ne']
    linarith
  let H := (D+U)/2
  have hdh : D < H := by unfold H;linarith
  have hhu : H < U := by unfold H;linarith
  have hH := hd.trans hdh
  exact ⟨H,(H-D)/H,U/H,hdh,div_pos (sub_pos.mpr hdh) hH,
    (div_lt_one hH).mpr (sub_lt_self _ hd),by rw [div_mul_cancel₀ _ hH.ne'];linarith,
    (one_lt_div hH).mpr hhu,by rwa [div_mul_cancel₀ _ hH.ne']⟩

def baseCost (n L : ℝ) := n * (n*L)
def tailCost (n π L a : ℝ) := n*π + 2 + Real.sqrt n * L/a
def queueFloor (n π R U : ℝ) := (n*π*R-1)/U

theorem chooseBatch {C U R π L a : ℝ} (hc : 0 ≤ C) (hu : 0 < U)
    (hr : C*U < R) (hp : 0 < π) (hl : 0 ≤ L) (ha : 0 < a) :
    ∃ n : ℕ, 0 < n ∧ C*tailCost n π L a < queueFloor n π R U := by
  have hv := mul_pos hp (sub_pos.mpr hr)
  obtain ⟨k,hk⟩ := exists_nat_gt ((C*U*(2+L/a)+1)/(π*(R-C*U)))
  have hk0 : 0 < (k:ℝ) := lt_trans (by positivity) hk
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by exact_mod_cast hk0)
  have h1 := (div_lt_iff₀ hv).mp hk
  have h2 := mul_lt_mul_of_pos_left h1 hk0
  have h3 := mul_le_mul_of_nonneg_left hk1
    (show 0 ≤ C*U*2+1 by positivity)
  refine ⟨k^2,pow_pos (by exact_mod_cast hk0) _,?_⟩
  unfold tailCost queueFloor
  rw [Nat.cast_pow,Real.sqrt_sq hk0.le,lt_div_iff₀ hu,mul_div_assoc]
  linarith only [h2,h3]

theorem chooseTrain {C U R π L a : ℝ} (hc : 0 ≤ C) (hu : 0 < U)
    (hr : C*U < R) (hp : 0 < π) (hl : 0 ≤ L) (ha : 0 < a) :
    ∃ n M : ℕ, 0 < n ∧ 0 < M ∧ ∀ d : ℝ, M*a ≤ d →
      C*(baseCost n L + d*tailCost n π L a) < d*queueFloor n π R U := by
  obtain ⟨n,hn,hn'⟩ := chooseBatch hc hu hr hp hl ha
  let δ := queueFloor n π R U - C*tailCost n π L a
  have hd : 0 < δ := sub_pos.mpr hn'
  obtain ⟨M,hM⟩ := exists_nat_gt ((C*baseCost n L)/(a*δ))
  have hb : 0 ≤ baseCost n L := by unfold baseCost;positivity
  have hm : 0 < (M:ℝ) := lt_of_le_of_lt (by positivity) hM
  refine ⟨n,M,hn,by exact_mod_cast hm,?_⟩
  intro d he
  have h := (div_lt_iff₀ (mul_pos ha hd)).mp hM
  have h' := mul_le_mul_of_nonneg_right he hd.le
  unfold δ at h h'
  linarith

end OFT
