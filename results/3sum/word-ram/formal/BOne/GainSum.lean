import BOne.GainLayers

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 8192
open scoped Classical Topology
namespace BOne.Gain
open Set Filter

/-! A finite level comparison. The mesh error is bounded by the
total available displacement divided by the number of intervals. -/

def support (F m : ℝ → ℝ) := ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
  F y ≤ F x + (y-x)*m x

theorem compare_sums {F G a b : ℝ → ℝ} (hf : support F a) (hg : support G b)
    (he : ∀ t ∈ Ioc (0:ℝ) 1, a t ≤ b t) : F 1-F 0 ≤ G 1-G 0 := by
  by_contra! h
  let z := F 1-F 0-(G 1-G 0)
  have hz : 0 < z := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((a 0 - a 1)/z))
  have hp : 0 < (n:ℝ) := (le_max_left _ _).trans_lt hn
  have hh (k : ℕ) (hk : k ≤ n) :
      F (k/n) - F 0 ≤ G (k/n) - G 0 + (a 0-a (k/n))/n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hi := ih (by omega)
      have hx : (k:ℝ)/n ∈ Icc (0:ℝ) 1 :=
        ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast (show k ≤ n by omega))⟩
      have hy : ((k:ℝ)+1)/n ∈ Ioc (0:ℝ) 1 :=
        ⟨by positivity,(div_le_one hp).mpr (by exact_mod_cast hk)⟩
      have hq := hf _ hx _ (Ioc_subset_Icc_self hy)
      have hl := hg _ (Ioc_subset_Icc_self hy) _ hx
      have hr := mul_le_mul_of_nonneg_left (he _ hy) (by positivity : 0 ≤ (n:ℝ)⁻¹)
      rw [Nat.cast_succ]
      simp only [div_eq_mul_inv] at hi hq hl hr ⊢
      linarith only [hi,hq,hl,hr]
  have h' := hh n le_rfl
  rw [div_self hp.ne'] at h'
  have hv := (div_lt_iff₀ hz).mp ((le_max_right _ _).trans_lt hn)
  exact (show (a 0-a 1)/n < z from (div_lt_iff₀ hp).mpr (hv.trans_eq (mul_comm _ _))).not_ge
    (by unfold z;linarith only [h'])

theorem support_mix {F G a b : ℝ → ℝ} (hf : support F a) (hg : support G b)
    {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    support (fun t => mix (F t) (G t) v) (fun t => mix (a t) (b t) v) := by
  intro x hx y hy
  unfold mix
  have h0 := hv.1
  have h1 := sub_nonneg.mpr hv.2
  linear_combination (1-v)*hf x hx y hy + v*hg x hx y hy

structure Graph (f : ℝ → ℝ) (p c B : ℝ) where
  arm : ℝ → ℝ
  min : ∀ t, Chosen f p c B t (arm t)

namespace Graph
variable {f : ℝ → ℝ} {p c B : ℝ}

theorem exists_graph (L : Leg f) (hp : 0 < p) (c : ℝ) (hB : 0 ≤ B) :
    Nonempty (Graph f p c B) :=
  ⟨⟨fun t => (L.cost_min hp c hB t).choose,fun t => (L.cost_min hp c hB t).choose_spec⟩⟩

variable (H : Graph f p c B)
def price (t : ℝ) := cost f p c t (H.arm t)
theorem supports : support H.price H.arm := by
  intro x _ y _
  have h := (H.min y).2 _ (H.min x).1
  simp only [price,cost] at h ⊢
  linarith only [h]

theorem unit (hB : 0 ≤ B) : H.price 1 ≤ c^2*value f p := by
  simpa only [price,cost,add_zero,mul_zero] using
    (H.min 1).2 0 ⟨le_rfl,hB⟩

theorem unit_eq (L : Leg f) (hp : 0 < p) (eq : c^2*slopeR f p⁻¹ = p^2)
    (hB : 0 ≤ B) : H.price 1 = c^2*value f p := by
  exact le_antisymm (H.unit hB) (by
    simpa only [price,cost,add_zero,mul_zero] using
      (best_unit L hp eq hB).2 _ (H.min 1).1)

theorem start_bounds (L : Leg f) (hp : 0 < p) (hB : 0 < B) :
    0 ≤ H.price 0 ∧ H.price 0 ≤ c^2/B := by
  have h := (H.min 0).2 B ⟨hB.le,le_rfl⟩
  have lo := (L.val_bounds (add_pos_of_pos_of_nonneg hp (H.min 0).1.1)).1
  have hi := (L.val_bounds (add_pos hp hB)).2.1
  simp only [price,cost,zero_mul,add_zero] at h ⊢
  rw [div_eq_mul_inv]
  exact ⟨mul_nonneg (sq_nonneg _) lo, h.trans
    (mul_le_mul_of_nonneg_left (hi.trans (inv_anti₀ hB (le_add_of_nonneg_left hp.le)))
      (sq_nonneg _))⟩
end Graph

end BOne.Gain
