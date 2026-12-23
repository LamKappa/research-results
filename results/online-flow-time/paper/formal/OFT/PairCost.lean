module

public import OFT.Window
public import OFT.Pressure
public import OFT.SRPT

/-! Both cost estimates refer to the same fixed input, including
the arrivals used only to convert queue differences to flow. -/
@[expose] public section

noncomputable section
namespace OFT.Pair
open Finset
open scoped Classical
variable {q M : ℕ}

def offlineCap (q M : ℕ) := (q+1:ℝ)*M+3*q*1021*scaleSum q
def onlineFloor (q M : ℕ) := 3*q*(M:ℝ)

theorem scaleSum_nn (q : ℕ) : 0 ≤ scaleSum q := sum_nonneg fun i _ => (power_pos i).le

namespace Layout
variable (L : Layout q)

def offline (M : ℕ) := packed (size (L.data M)) (L.whenRun M)

theorem offline_ok (M : ℕ) :
    Legal true (release (L.data M)) (size (L.data M)) (L.offline M) := by
  have hs : ∀ j, release (L.data M) j ≤ L.whenRun M j := by
    rintro (⟨i,j⟩|j)
    · exact L.old_start M i j
    · exact le_rfl
  have h := (L.disjoint M).feasible (fun i => (L.data M i).nr.nn) (fun i => (L.data M i).pn) hs
  exact ⟨h,fun _ => packed_slots h (fun i => (L.data M i).pi) (L.when_nat)⟩

theorem single_cost (M : ℕ) (i : Fin q) (j : Role) :
    (L.offline M).C (.inl (i,j)) - release (L.data M) (.inl (i,j)) ≤
      1021*scaleSum q + if j ∈ L.deferred i then (M:ℝ) else 0 := by
  change L.whenOld M i j + (L.job i j).p - (L.job i j).r ≤ _
  have hr := (L.job i j).nr.nn
  have ht := L.total_le
  by_cases h : j ∈ L.deferred i
  · rw [ite_eq_left h,whenOld,ite_eq_left h]
    linarith [L.later_le M i,L.job_cap i j]
  · rw [ite_eq_right h,add_zero]
    linarith [L.early_le M h,scaleSum_nn q]

theorem triple_cost (M : ℕ) (i : Fin q) :
    (∑ j : Role, ((L.offline M).C (.inl (i,j)) - release (L.data M) (.inl (i,j)))) ≤
      3*1021*scaleSum q + M := by
  have he := sum_le_sum (s:=univ) fun j _ => L.single_cost M i j
  rw [sum_add_distrib,←sum_filter] at he
  have hh : (univ.filter fun j => j ∈ L.deferred i) = L.deferred i := by ext;simp
  rw [hh,sum_const,sum_const,card_univ,role_card,show (L.deferred i).card = 1 from
    (L.rounds i).pack.late_card] at he
  simp only [nsmul_eq_mul,Nat.cast_one,Nat.cast_ofNat,one_mul] at he
  exact he.trans_eq (by ring)

theorem offline_cost (M : ℕ) :
    (L.offline M).flow (release (L.data M)) ≤ offlineCap q M := by
  rw [Run.flow,Fintype.sum_sum_type,Fintype.sum_prod_type]
  have hh (j : Fin M) :
      (L.offline M).C (.inr j) - release (L.data M) (.inr j) = 1 := by
    change L.trainTime j + 1 - L.trainTime j = _
    ring
  simp only [hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have he := sum_le_sum (s:=univ) fun i _ => L.triple_cost M i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  exact (add_le_add he le_rfl).trans_eq (by unfold offlineCap; ring)

theorem opt_cost (M : ℕ) : opt (release (L.data M)) (size (L.data M)) ≤ offlineCap q M :=
  (opt_le (L.offline_ok M).1).trans (L.offline_cost M)

end Layout

theorem fixed_cost (P : Agent (Jobs q M)) : ∃ D : Data (Jobs q M),
    onlineFloor q M ≤ (P.run D).flow (release D) ∧ opt (release D) (size D) ≤ offlineCap q M := by
  obtain ⟨L,hh⟩ := Layout.force_all P
  exact ⟨L.data M,L.online_cost P hh,L.opt_cost M⟩

theorem fixed_gap (P : Agent (Jobs q M)) {C : ℝ} (hc : 0 ≤ C)
    (hg : C*offlineCap q M < onlineFloor q M) : ∃ D : Data (Jobs q M),
      C*opt (release D) (size D) < (P.run D).flow (release D) := by
  obtain ⟨D,he,ho⟩ := fixed_cost P
  exact ⟨D,(mul_le_mul_of_nonneg_left ho hc).trans_lt (hg.trans_le he)⟩

theorem beat_two (P : Agent (Jobs 3 M)) (hm : 18*1021*scaleSum 3 < (M:ℝ)) :
    ∃ D : Data (Jobs 3 M), 2*opt (release D) (size D) < (P.run D).flow (release D) := by
  refine fixed_gap P (by norm_num) ?_
  unfold onlineFloor offlineCap;push_cast;linarith

theorem amplify {C : ℝ} (hc : 0 ≤ C) (h : C < 3) :
    ∃ q M : ℕ, 0 < q ∧ 0 < M ∧ C*offlineCap q M < onlineFloor q M := by
  obtain ⟨q,hq⟩ := exists_nat_gt (C/(3-C))
  have h3 : 0 < 3-C := sub_pos.mpr h
  have hn : 0 < (q:ℝ) := (div_nonneg hc h3.le).trans_lt hq
  have hd : 0 < 3*q-C*(q+1:ℝ) := by linarith [(div_lt_iff₀ h3).mp hq]
  obtain ⟨M,hM⟩ := exists_nat_gt (C*(3*q*1021*scaleSum q)/(3*q-C*(q+1:ℝ)))
  have hs := scaleSum_nn q
  have hm : 0 < (M:ℝ) := lt_of_le_of_lt (by positivity) hM
  refine ⟨q,M,by exact_mod_cast hn,by exact_mod_cast hm,?_⟩
  unfold onlineFloor offlineCap
  linarith only [(div_lt_iff₀ hd).mp hM]

end OFT.Pair
