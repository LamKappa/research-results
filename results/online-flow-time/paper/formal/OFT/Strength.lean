module

public import OFT.Lists

/-! Equation (10), as an attained finite maximum. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical
variable {g u : Gaps} {d L : ℝ}

theorem finite_terms (g : Gaps) : {L | LTerm g L}.Finite := by
  have hf := (g.inits.toFinset.finite_toSet.prod g.toFinset.finite_toSet).image
    (fun p => lastRatio p.1 p.2)
  apply (hf.insert 1).subset
  rintro L (e|⟨u,d,z,_,rfl,rfl⟩)
  · exact Or.inl e
  · refine Or.inr ⟨(u,d),⟨?_,?_⟩,rfl⟩
    · exact List.mem_toFinset.mpr ((List.mem_inits ..).mpr
        ((List.prefix_append u [d]).trans (List.prefix_append _ _)))
    · simp

def terms (g : Gaps) : Finset ℝ := (finite_terms g).toFinset
@[simp] theorem mem_terms : L ∈ terms g ↔ LTerm g L := Set.Finite.mem_toFinset _
theorem terms_ne (g : Gaps) : (terms g).Nonempty := ⟨1,mem_terms.mpr (Or.inl rfl)⟩
def strength (g : Gaps) := (terms g).max' (terms_ne g)

theorem strength_term (g : Gaps) : LTerm g (strength g) := mem_terms.mp (max'_mem ..)
theorem LTerm.le (h : LTerm g L) : L ≤ strength g := le_max' _ _ (mem_terms.mpr h)
theorem strength_one (g : Gaps) : 1 ≤ strength g := LTerm.le (Or.inl rfl)

theorem maxGap_append (u v : Gaps) : MaxGap (u++v) = max (MaxGap u) (MaxGap v) := by
  induction u with
  | nil => simp [max_eq_right (maxGap_nonneg v)]
  | cons a u ih => simp [ih,max_assoc]

theorem maxGap_last (u : Gaps) {d : ℝ} (hd : 0 < d) :
    MaxGap (u++[d]) = max (MaxGap u) d := by simp [maxGap_append,max_eq_left hd.le]

theorem last_ge (hp : Positive u) (hn : u ≠ []) (hd : 0 < d) :
    (u++[d]).sum / MaxGap (u++[d]) ≤ lastRatio u d := by
  rw [List.sum_append,List.sum_singleton,maxGap_last u hd,lastRatio]
  rcases le_total d (MaxGap u) with e|e
  · rw [max_eq_left e,min_eq_left e]
  · rw [max_eq_right e,min_eq_right e,add_div,add_div,div_self hd.ne',
      div_self (maxGap_pos hp hn).ne']
    exact add_le_add (div_le_div_of_nonneg_left hp.sum_nonneg (maxGap_pos hp hn) e) le_rfl

theorem rho_le_strength (pg : Positive g) : rho g ≤ strength g := by
  apply (rho_iff pg (zero_le_one.trans (strength_one _))).mpr
  intro u v e
  subst g
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u d _ =>
    have hp := pg.of_append
    have hd : 0 < d := hp _ (by simp)
    rw [←div_le_iff₀ (maxGap_pos hp (by simp))]
    by_cases hn : u = []
    · subst u
      simp [max_eq_left hd.le,hd.ne',strength_one]
    exact (last_ge hp.of_append hn hd).trans (LTerm.le (Or.inr ⟨_,_,_,hn,rfl,rfl⟩))

theorem strength_le (pg : Positive g) (ng : g ≠ []) :
    strength g ≤ min (g.length:ℝ) (1+rho g) := by
  generalize he : strength g = L
  have h : LTerm g L := he ▸ strength_term g
  rcases h with rfl|⟨u,d,z,hn,rfl,rfl⟩
  · have hp : 1 ≤ g.length := List.length_pos_iff.mpr ng
    exact le_min (by exact_mod_cast hp) (le_add_of_nonneg_right (rho_nn _))
  have hu := pg.of_append.of_append
  have hD := maxGap_pos hu hn
  have hh : lastRatio u d ≤ 1+u.sum/MaxGap u := by
    have h1 := div_le_div_of_nonneg_right (min_le_right d (MaxGap u)) hD.le
    rw [div_self hD.ne'] at h1
    rw [lastRatio,add_div];linarith
  have he' := List.prefix_append (u++[d]) z
  refine hh.trans (le_min ?_ (add_le_add le_rfl (rho_ge ((List.prefix_append ..).trans he'))))
  have hl := (div_le_iff₀ hD).mpr (sum_le_len_max u)
  simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
  linarith [Nat.cast_nonneg (α:=ℝ) z.length]

end OFT
