import RP.SF167.RecordClock
namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode
open scoped Classical
variable {V E : Type}
    {T : Finset (Era V E)} {r q : Era V E}

/-- A prefix of the positive eras has a unique price-height, including at
coincident events. No claim on the ordering of zero-length intervals. -/
def height (T : Finset (Era V E)) (A : Era V E → Prop) :=
  ∑ r ∈ T with A r, 2*r.len

def Lower (T : Finset (Era V E)) (A : Era V E → Prop) :=
  ∀ r ∈ T, ∀ q ∈ T, q.finish ≤ r.finish → A r → A q

variable {A D' : Era V E → Prop}

theorem height_nn (T : Finset (Era V E)) (A : Era V E → Prop) : 0 ≤ height T A :=
  sum_nonneg fun r _ => mul_nonneg (by norm_num) r.pos.le

theorem incl (he : ∀ r ∈ T, A r → D' r) : height T A ≤ height T D' := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro r hr
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨h₁,he r h₁ h₂⟩
  · exact fun r _ _ => mul_nonneg (by norm_num) r.pos.le

theorem same (he : ∀ r ∈ T, A r ↔ D' r) : height T A = height T D' :=
  le_antisymm (incl fun r hr => (he r hr).mp) (incl fun r hr => (he r hr).mpr)

theorem height_step (hn : r ∉ T) (A : Era V E → Prop) :
    height (insert r T) A = height T A + if A r then 2*r.len else 0 := by
  have ne : r ∉ T.filter A := fun h => hn (mem_filter.mp h).1
  unfold height
  rw [filter_insert]
  split
  · rw [sum_insert ne,add_comm]
  · rw [add_zero]

theorem layers (T : Finset (Era V E)) (A : Era V E → Prop) :
    height T A = ∑ r ∈ T, if A r then 2*r.len else 0 := sum_filter _ _

theorem portion (he : ∀ r ∈ T, D' r → A r) :
    height T (fun r => A r ∧ ¬ D' r) = height T A - height T D' := by
  rw [layers,layers,layers,← sum_sub_distrib]
  apply sum_congr rfl
  intro r hr
  by_cases hd : D' r
  · simp [hd,he _ hr hd]
  · simp [hd]

theorem share (hA : Lower T A) (hB : Lower T D') :
    (∀ r ∈ T, A r → D' r) ∨ (∀ r ∈ T, D' r → A r) := by
  by_cases h : ∀ r ∈ T, A r → D' r
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨r,hr,h₁,h₂⟩ := h
  intro q hq hD
  rcases le_total q.finish r.finish with hl|hl
  · exact hA _ hr _ hq hl h₁
  exact False.elim (h₂ (hB _ hq _ hr hl hD))

theorem inter (hA : Lower T A) (hB : Lower T D') :
    height T (fun r => A r ∧ D' r) = min (height T A) (height T D') := by
  rcases share hA hB with he|he
  · rw [min_eq_left (incl he)]
    exact same fun q hq => ⟨And.left,fun ha => ⟨ha,he _ hq ha⟩⟩
  · rw [min_eq_right (incl he)]
    exact same fun q hq => ⟨And.right,fun hd => ⟨he _ hq hd,hd⟩⟩

theorem height_diff (hA : Lower T A) (hB : Lower T D') :
    height T (fun r => A r ∧ ¬ D' r) = max 0 (height T A - height T D') := by
  have hh := portion (T:=T) (A:=A) (D':=fun r => A r ∧ D' r) fun _ _ => And.left
  rw [inter hA hB] at hh
  calc
    _ = height T (fun r => A r ∧ ¬(A r ∧ D' r)) := same fun _ _ => by tauto
    _ = _ := by
      rw [hh]
      rcases le_total (height T A) (height T D') with h|h
      · rw [min_eq_left h,max_eq_left (sub_nonpos.mpr h),sub_self]
      · rw [min_eq_right h,max_eq_right (sub_nonneg.mpr h)]

end
end R65.Public
