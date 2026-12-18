import RP.SF18.RiskSum
namespace RSF
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}


def validZone (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (s : ℚ)
    (l : Shift) (r : Era V E) (C : Finset V) :=
  reserve g P F T r C < 1 ∧ ¬broken s l r.finish

def gap (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (s : ℚ)
    (l : Shift) (r : Era V E) (C : Finset V) : ℚ :=
  if validZone g P F T s l r C then 0 else 1

def totalGap (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (s : ℚ) (l : Shift) :=
  ∑ r ∈ T, ∑ C ∈ clusters g r, gap g P F T s l r C * r.len

def brokenFee (g : Net V E D) (T : Finset (Era V E)) (s : ℚ) (l : Shift) :=
  ∑ r ∈ T, if broken s l r.finish then groupCharge g r else 0

omit [Fintype D] in
theorem group_total (r : Era V E) : groupCharge g r =
    2 * (∑ _ ∈ clusters g r, r.len) := by
  simp only [sum_const,nsmul_eq_mul,groupCharge,Net.spread,clusters]
  ring

omit [Fintype D] in
theorem group_nn (g : Net V E D) (r : Era V E) : 0 ≤ groupCharge g r := by
  rw [group_total]
  exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => r.pos.le)

omit [Fintype D] in
theorem break_le (s : ℚ) (r : Era V E) :
    (∑ l : Shift, if broken s l r.finish then groupCharge g r else 0)
       ≤ groupCharge g r := by
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (group_nn g r) (by exact_mod_cast one_break s r.finish)

include hc in
omit [Fintype D] in
theorem select_floor (s : ℚ) :
    ∃ l, brokenFee g T s l ≤ ε*Y := by
  obtain ⟨l,_,hmin⟩ := exists_min_image univ (brokenFee g T s) univ_nonempty
  have hsum := sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul,card_univ] at hsum
  have hcard : (Fintype.card Shift:ℚ) = 1000000000000 := by simp [Shift]
  rw [hcard] at hsum
  unfold brokenFee at hsum
  rw [sum_comm] at hsum
  have hm := hsum.trans (sum_le_sum (fun r _ => break_le s r))
  rw [hc.bill] at hm
  exact ⟨l,by unfold brokenFee ε; linarith only [hm]⟩

theorem gap_bound (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (s : ℚ) (l : Shift) (r : Era V E) :
    (∑ C ∈ clusters g r, gap g P F T s l r C * r.len) ≤
    (∑ C ∈ clusters g r, reserve g P F T r C * r.len) +
    if broken s l r.finish then groupCharge g r else 0 := by
  by_cases hb : broken s l r.finish
  · rw [ite_eq_left hb,group_total]
    have hn := sum_nonneg (s:=clusters g r) fun C _ =>
      mul_nonneg (reserve_nn g P F T r C) r.pos.le
    have h₁ := sum_nonneg (s:=clusters g r) (fun _ _ => r.pos.le)
    simp only [gap,validZone,hb,not_true_eq_false,and_false,ite_false,one_mul]
    linarith only [hn,h₁]
  · rw [ite_eq_right hb,add_zero]
    apply sum_le_sum
    intro C _
    apply mul_le_mul_of_nonneg_right _ r.pos.le
    unfold gap
    split
    · exact reserve_nn _ _ _ _ _ _
    next h' => exact le_of_not_gt fun h => h' ⟨h,hb⟩

include hc
theorem good_shift (hf : g.Minimal P F) (hh : g.Progress P g.cost h)
    (hy : Y ≤ g.bill F) (s : ℚ) :
    ∃ l, totalGap g P F T s l ≤ 3*ε*g.bill F := by
  obtain ⟨l,hl⟩ := select_floor hc s
  have hs := sum_le_sum (s:=T) fun r _ => gap_bound g P F T s l r
  rw [sum_add_distrib] at hs
  refine ⟨l,hs.trans ?_⟩
  change _ + brokenFee g T s l ≤ _
  linarith only [total_reserve hc hf hh,hl,mul_le_mul_of_nonneg_left hy eps_pos.le]

theorem regular (hr : r ∈ T) (hu : U ∈ localRows g r C) (hs : Floor T s)
    (hn : validZone g P F T s l r C)
    (hJ : J ∈ owners g P F (word g U)) (hJ' : J' ∈ owners g P F (word g U)) :
    zone g P F T s l J = zone g P F T s l J' ∧ count g P F r J ≤ baseRank := by
  have hu' := still_usual hn.1
  exact ⟨zone_from_population hc hr (match_band hc hs hr hu hu' hn.2 hJ)
    (match_band hc hs hr hu hu' hn.2 hJ') (not_full hs hr hn.1 l),
    (hu' J (owner_group hc hr hu hJ).1 (owner_group hc hr hu hJ).2).1⟩
end Era
end
end RSF

