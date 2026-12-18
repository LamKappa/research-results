import RP.Relay.Smaller
namespace Relay
theorem two_up {x y} (hx : x ≤ y) : two x ≤ two y :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by norm_num [V]))
theorem three_up {x y} (hx : x ≤ y) : three x ≤ three y :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by norm_num [V₃]))
theorem pre_up {x y} (hx : x ≤ y) : pre x ≤ pre y :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left hx (by norm_num [V,h]))
theorem bonus_up {x y} (hx : x ≤ y) : pre x-three x ≤ pre y-three y := by
  unfold pre three
  norm_num [V,V₃,h]
  linarith only [hx]

namespace Box
variable {v w : Box} {q : Reply}

theorem Sub.income (i : Sub v w) (m n : ℕ) :
    w.income m n ≤ v.income m n := by
  unfold Box.income
  rw [i.pflag]
  by_cases h : 0 < m
  · rw [ite_eq_left h,ite_eq_left h]
    linarith only [i.c]
  · rw [ite_eq_right h,ite_eq_right h]

theorem Sub.requirement (i : Sub v w) (m n : ℕ) : v.requirement m n ≤ w.requirement m n := by
  have hw := i.legal.1
  have hr := i.income m n
  have h₀ := add_le_add (mul_le_mul_of_nonneg_left (two_up i.later) (Nat.cast_nonneg m))
    (mul_le_mul_of_nonneg_left (three_up i.later) (Nat.cast_nonneg n))
  have h₁ : (if m+n < 2 then pre v.eu else 0) ≤ (if m+n < 2 then pre w.eu else 0) := by
    split
    · exact pre_up i.later
    · exact le_rfl
  have h₂ := mul_le_mul i.a (max_le_max (le_refl (0:ℚ))
    (show w.income m n-η ≤ v.income m n-η by linarith only [hr]))
    (le_max_left ..) (hw.trans i.a)
  let t : ℚ := if m < 2 then ω else 0
  have h₃ := mul_le_mul i.a (max_le_max (le_refl (0:ℚ))
    (show 69/100+w.income m n-t-η ≤ 69/100+v.income m n-t-η by linarith only [hr]))
    (le_max_left ..) (hw.trans i.a)
  unfold t at h₃
  exact max_le_max (sub_le_sub h₀ h₂)
    (sub_le_sub (add_le_add (add_le_add h₀ h₁) le_rfl) h₃)

theorem Sub.D (i : Sub v w) (m : ℕ) : v.D m ≤ w.D m :=
  max_le_max (i.requirement m _) (max_le_max (i.requirement m _) (i.requirement m _))

theorem Sub.bulk (i : Sub v w) : v.bulk ≤ w.bulk :=
  max_le_max (two_up i.later) (max_le_max (i.D 0) (max_le_max (i.D 1) (i.D 2)))

theorem Sub.T (i : Sub v w) {m : ℕ} (hm : m ≤ 3) : v.T m ≤ w.T m := by
  have h₀ : (m:ℚ) ≤ 3 := by exact_mod_cast hm
  exact add_le_add (mul_le_mul_of_nonneg_left (two_up i.later) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (three_up i.later) (sub_nonneg.mpr h₀))

theorem Sub.Tn (i : Sub v w) {m : ℕ} (hm : m ≤ 3) : v.Tn m ≤ w.Tn m := by
  unfold Box.Tn
  apply add_le_add _ le_rfl
  apply add_le_add (i.T hm)
  split
  · exact bonus_up i.later
  · exact le_rfl

theorem Sub.mixed (i : Sub v w) (hq : q.ok) (h : w.mixed q) : v.mixed q := by
  simp only [Box.mixed, Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at h ⊢
  have hb := mul_le_mul_of_nonneg_right i.b hq.1
  have ht := mul_le_mul_of_nonneg_right i.f hq.2.2.2.2.1
  have ht' := mul_le_mul_of_nonneg_left ht Jpos.le
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro m hm
    apply (i.D _).trans
    have hh := h.1.1 m hm
    unfold roster at hh
    linarith only [hb,ht',hh]
  · intro m hm
    have hm' : m ≤ 3 := by omega
    obtain ⟨h1,h2⟩ := h.1.2 m hm
    have hh := mul_le_mul_of_nonneg_right i.a
      (show (0:ℚ) ≤ 69/100-ω-η by norm_num [ω,η])
    exact ⟨(i.T hm').trans (by linarith only [hb,h1]),
      (i.Tn hm').trans (by linarith only [h2,hb,hh])⟩
  · exact i.bulk.trans (by linarith only [hb,ht',h.2])

end Box
end Relay

