import Param.FFLoad

/-! The two load inequalities are combined before summing groups of
marked occurrences. The volume charge is retained in the public bound. -/
namespace OBP.Param
open FF

theorem ratio_charge (r : ℕ) :
    ratio r - 1 = ((r:ℝ)+1)^2 / ((r:ℝ)^2+r+1) := by
  unfold ratio
  have hp : 0 < (r:ℝ)^2+r+1 := by positivity
  field_simp
  ring

theorem group_charge {r : ℕ} (hr : 3 ≤ r) (l : List Marked)
    (ho : Ordered l) (hf : Fits (marks l)) (hl : ∀ b ∈ l, Limited r b) :
    (l.length:ℝ) ≤ 1 + (ratio r - 1)*weight l := by
  obtain ⟨hv,t,hc⟩ := hf
  cases l with
  | nil => simp [weight]
  | cons x l =>
    rw [List.length_cons,Nat.cast_succ,ratio_charge,add_comm (1:ℝ),add_le_add_iff_right]
    by_cases he : l = []
    · subst l
      simp only [weight,add_zero,List.length_nil,Nat.cast_zero]
      exact mul_nonneg (by positivity) (volume_nonneg x.pos)
    have hk : 1 ≤ l.length := by exact List.length_pos_iff.mpr he
    have he' := envelope (by exact_mod_cast hr : (3:ℝ) ≤ r) (by exact_mod_cast hk)
      (size_bound (by omega) x l he ho hc hl)
      (w := x.w.s)
      (by rw [weight]; linarith [chain x l ho hc,x.bound])
      (by rw [weight]; linarith [star x l ho hc,x.bound])
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [he']

theorem charge {r n : ℕ} {s : Bin} (hr : 3 ≤ r) (h : Pack n s) (hp : Positive s)
    (l : List Marked) (ho : Ordered l) (hm : marks l ≤ s) (hl : ∀ b ∈ l, Limited r b) :
    (l.length:ℝ) ≤ n + (ratio r - 1)*weight l := by
  induction h generalizing l with
  | nil =>
    cases l with
    | nil => simp [weight]
    | cons x l => simp [marks] at hm
  | @add n s b hf _ ih =>
    obtain ⟨a,c,ha,hc,sa,sc,hlen,hw⟩ := split_marks l b s hm
    obtain ⟨hv,t,ht⟩ := hf
    have hfits : Fits (marks a) :=
      ⟨(volume_le (positive_sub hp (Multiset.le_add_right _ _)) sa).trans hv, t,
        fun x hx => ht x (Multiset.mem_of_le sa hx)⟩
    have hg := group_charge hr a (ho.sublist ha) hfits (fun y hy => hl y (ha.subset hy))
    have hi := ih (positive_sub hp (Multiset.le_add_left _ _)) c (ho.sublist hc) sc
      (fun y hy => hl y (hc.subset hy))
    rw [hlen,hw,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith

theorem small_charge {η : ℝ} {r : ℕ} (band : Band r η) (A : Online) (h : IsFF A)
    {xs : List Item} (hv : Input η xs) :
    (cost A xs : ℝ) ≤ opt xs + (ratio r - 1)*vol (xs : Bin) := by
  have hp := FF.positive_input hv.1
  obtain ⟨l,hl,hm,hw⟩ := FF.mark_all (A.run xs)
    (fun b hb => (A.good hv.1 b hb).1) (by rw [A.contents hv.1]; exact hp)
  have ho := FF.invariant A h hv.1
  rw [← hl,List.pairwise_map] at ho
  rw [A.contents hv.1] at hm hw
  have limited : ∀ b ∈ l, Limited r b := by
    intro b hb x hx
    apply le_trans _ band.2.2
    apply hv.2
    change x ∈ (xs : Bin)
    rw [← A.contents hv.1, ← hl]
    exact Multiset.mem_of_le (FF.subbin (List.mem_map_of_mem hb)) hx
  rw [cost,← hl,List.length_map,← hw]
  exact charge band.1 (opt_pack hv.1) hp l ho hm limited

theorem upper {η R : ℝ} (hc : Curve η R) : Upper η R := by
  refine ⟨⟨_,restrict_first η⟩,?_⟩
  intro A hA xs hv
  rw [← A.total_cost hv]
  rcases hc with ⟨_,rfl⟩ | ⟨r,h,rfl⟩
  · linarith only [ff_charge A.total (A.total_first hA) xs hv.1]
  · exact small_charge h A.total (A.total_first hA) hv
end OBP.Param
