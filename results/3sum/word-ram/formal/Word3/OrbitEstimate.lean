import Word3.OrbitRates

/-!
The two moment estimates for fixed or independent labels. The second
label is sampled uniformly from one histogram class. The factor from
tilting cancels exactly for every pair of labels.
-/
noncomputable section
set_option autoImplicit false
namespace Word3.Orbit
open Finset
open scoped BigOperators

variable {G : Type*} [Fintype G] [DecidableEq G] {k : ℕ}

theorem same_label (s : Layout G k) (a b : ℝ)
    (hpos : 0 ≤ a) (hb : ∀ i : Mask, (𝔼 r : Slot, a ^ cross i i r) ≤ b) :
    (𝔼 r : G → Slot, a ^ J s s r) ≤ b ^ Fintype.card G := by
  have he := avg_prod (fun (g:G) (r:Slot) => a ^ cross (s.val g) (s.val g) r)
  simp only [prod_pow_eq_pow_sum] at he
  unfold J
  rw [he,← card_univ,←prod_const]
  exact prod_le_prod₀ (fun _ _ => avg_nonneg fun _ => pow_nonneg hpos _)
    fun _ _ => hb _

theorem different_label [Nonempty G] (hk : 0 < k) (hN : Fintype.card G = 192632*k)
    (s : Layout G k) (r : G → Slot)
    (a : ℝ) (ha : 0 ≤ a) (u : Mask → ℕ) (hu : ∀ i, 0 < u i)
    (b : Mask → ℝ) (hb : ∀ i v,
      (∑ j : Mask, (perMask j : ℝ) * a^cross i j v * u j) ≤ 192632 * b i * (u i:ℝ)) :
    (𝔼 t : Layout G k, a ^ J s t r) ≤
      ((Fintype.card G:ℝ)+1)^14 * ∏ i, b i ^ counts k i := by
  let L (g : G) (j : Mask) := a ^ cross (s.val g) j (r g) * (u j : ℝ)
  let U (g : G) := b (s.val g) * (u (s.val g):ℝ)
  have hL (g : G) (j : Mask) : 0 ≤ L g j := by unfold L; positivity
  have hU (g : G) : ∑ j, (counts k j : ℝ) * L g j ≤ (Fintype.card G:ℝ) * U g := by
    rw [hN]
    have h := mul_le_mul_of_nonneg_left (hb (s.val g) (r g)) (Nat.cast_nonneg k)
    rw [mul_sum] at h
    apply le_trans _ (h.trans_eq ?_)
    · apply le_of_eq
      apply sum_congr rfl
      intro i _
      unfold counts L
      push_cast
      ring
    · unfold U
      push_cast
      ring
  let W := ∏ i, (u i : ℝ) ^ counts k i
  have hw : 0 < W := prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (hu i)) _
  have hh := histogram_expect (counts k) ((counts_sum k).trans hN.symm)
    (count_pos hk) L hL U hU
  have h1 (t : Layout G k) : (∏ g, L g (t.val g)) = a ^ J s t r * W := by
    unfold L
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, hist_prod t.val (fun i => (u i:ℝ)), t.property]
    rfl
  have h2 : (∏ g, U g) = (∏ i, b i ^ counts k i) * W := by
    unfold U
    rw [prod_mul_distrib,hist_prod s.val b,hist_prod s.val (fun i => (u i:ℝ)),s.property]
  rw [avg_congr h1,← expect_mul,h2,card_mask,←mul_assoc] at hh
  exact (mul_le_mul_iff_left₀ hw).mp hh

theorem distinct_low [Nonempty G] (hk : 0 < k) (hN : Fintype.card G = 192632*k)
    (s : Layout G k) (r : G → Slot) :
    (𝔼 t : Layout G k, (1/2:ℝ) ^ J s t r) ≤
      ((Fintype.card G:ℝ)+1)^14 * (1 / 2 ^ (169888*k)) :=
  (different_label hk hN s r _ (by norm_num) lowTilt lowTilt_pos lowRate low_avg).trans
    (mul_le_mul_of_nonneg_left (distinct_saving k) (by positivity))

theorem distinct_high [Nonempty G] (hk : 0 < k) (hN : Fintype.card G = 192632*k)
    (s : Layout G k) (r : G → Slot) :
    (𝔼 t : Layout G k, (2:ℝ) ^ J s t r) ≤
      ((Fintype.card G:ℝ)+1)^14 * (5/2) ^ Fintype.card G := by
  have hh := different_label hk hN s r 2 (by norm_num) highTilt highTilt_pos
    (fun _ => 5/2) high_avg
  rw [prod_pow_eq_pow_sum,counts_sum,←hN] at hh
  exact hh

end Word3.Orbit
