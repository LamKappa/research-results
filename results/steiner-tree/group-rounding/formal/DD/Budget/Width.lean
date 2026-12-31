import DD.Budget.Quotient
/-! Finite spatial layer facts. Everywhere below a length test has the
same right-closed convention. -/
namespace DD.Budget
noncomputable section

variable {f g : ℝ → ℝ} {l a b c : ℝ}

theorem width_le {u : ℝ} (h : ∀ t, 0 < t → f t ≤ g t)
    (hi : ∀ t, u < t → 0 < t → f t = g t)
    (lim : ∀ t, 0 < t → g t-f t ≤ c) : width f ≤ width g := by
  rw [←sub_nonneg,←map_sub]
  refine spatial.positive ((Step.length u).scale c) (fun t ht => ?_)
  have z : 0 < t := ht
  refine ⟨sub_nonneg.mpr (h t z),?_⟩
  change g t - f t ≤ c * upto u t
  by_cases e : t ≤ u
  · rw [upto,ite_eq_left e,mul_one]
    exact lim t z
  · rw [hi t (lt_of_not_ge e) z,sub_self,upto,ite_eq_right e,mul_zero]

theorem width_ext (h : ∀ t, 0 < t → f t = g t) : width f = width g := by
  apply le_antisymm
  · exact width_le (c:=0) (u:=0) (fun t ht => (h t ht).le)
      (fun t _ ht => h t ht) fun t ht => by simp [h t ht]
  · exact width_le (c:=0) (u:=0) (fun t ht => (h t ht).ge)
      (fun t _ ht => (h t ht).symm) fun t ht => by simp [h t ht]

theorem upto_nonneg (x t) : 0 ≤ upto x t := by rw [upto];split <;> norm_num
theorem upto_le (x t) : upto x t ≤ 1 := by rw [upto];split <;> norm_num
theorem upto_mono (h : a ≤ b) (t : ℝ) : upto a t ≤ upto b t := by
  unfold upto
  split_ifs <;> first | exact le_rfl | exact zero_le_one | linarith

theorem upto_min (a b t : ℝ) : upto (min a b) t = upto a t * upto b t := by
  simp only [upto,le_min_iff];split_ifs <;> simp_all

theorem upto_max (a b t : ℝ) : upto (max a b) t = max (upto a t) (upto b t) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (upto_mono h t)]
  · rw [max_eq_left h,max_eq_left (upto_mono h t)]

def slab (a b : ℝ) (t : ℝ) := if a < t ∧ t ≤ b then (1:ℝ) else 0

theorem slab_eq (a b t : ℝ) : slab a b t = upto b t - upto (min a b) t := by
  simp only [slab,upto,le_min_iff]
  split_ifs <;> norm_num <;> grind

theorem width_slab (a b : ℝ) : width (slab a b) = max 0 b - max 0 (min a b) := by
  have e : slab a b = upto b - upto (min a b) := funext (slab_eq a b)
  rw [e,map_sub,length,length]

theorem paid_slab (l : 0 ≤ a) (r : a ≤ b) : width (slab a b) = b-a := by
  rw [width_slab,min_eq_left r,max_eq_right l,max_eq_right (l.trans r)]
theorem paid_upto (r : 0 ≤ a) : width (upto a) = a := (length _).trans (max_eq_right r)

theorem spatial_expr (F : ℝ → ℝ) {c : ℝ}
    (hc : ∀ t, 0 < t → 0 ≤ F t ∧ F t ≤ c)
    {z : ℝ} (stop : ∀ t, 0 < t → z < t → F t = 0) :
    0 ≤ width F ∧ width F ≤ c * max 0 z := by
  have b : ∀ t, height t → 0 ≤ F t ∧ F t ≤ (c • upto z) t := by
    intro t h
    by_cases e : t ≤ z
    · simpa only [Pi.smul_apply,smul_eq_mul,upto,ite_eq_left e,mul_one] using hc t h
    · simp [stop t h (lt_of_not_ge e),upto,e]
  refine ⟨spatial.positive ((Step.length z).scale c) b,?_⟩
  have th := (Step.length z).scale c
  rw [← spatial.agrees th]
  refine width_le (c:=c) (u:=z) (fun t ht => (b t ht).2) ?_ ?_
  · intro t e h; simp [stop t h e,upto,e.not_ge]
  · intro t h
    have p : 0 ≤ c := (hc t h).1.trans (hc t h).2
    exact (sub_le_self _ (hc t h).1).trans (mul_le_of_le_one_right p (upto_le z t))

end
end DD.Budget
