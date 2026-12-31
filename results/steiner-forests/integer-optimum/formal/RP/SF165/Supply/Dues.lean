import RP.SF165.Rate.Rows
import RP.SF167.SiteTypes

/-! One price and one mode for the entire signature. The four columns
include exceptional occurrences in their entirety. -/
namespace R65.Supply.Pins
noncomputable section
open R65.Rate (Span Col)
open R67.Price (Stats SlotType)
open scoped Classical

namespace Dues

def standard (s : ℚ) := Stats.vector (min s 1) (min s 2) (min s 1) 0
def short (y : Span) (s : ℚ) :=
  let t := Stats.factor (s*y.total) y.first
  Stats.vector t (2*t) t 0
def long (y : Span) (u : ℚ) :=
  let t := Stats.factor (u*y.total) y.alternative
  Stats.vector t (2*t) (2*t) 0

def takeAlt (y : Span) (s f : ℚ) :=
  decide (min (s*y.total) y.first < min (max 0 (s-Cfg.R*f)*y.total) y.alternative)

def income (y : Span) (s f : ℚ) (flex : Bool) :=
  if flex then y.bothWays s f else y.standard s

def tags (y : Span) (s f : ℚ) (flex : Bool) :=
  if flex then
    if takeAlt y s f then long y (max 0 (s-Cfg.R*f)) else short y s
  else standard s

def receipt (y : Span) (s f : ℚ) (alt : Bool) :=
  if alt then max 0 (s-Cfg.R*f)*y.total else min 2 s*y.total

def dot (y : Span) (k : SlotType → ℚ) :=
  k .one*y.single + k .pass*y.via + k .away*y.other + k .many*y.wide

def allowed (alt : Bool) (k : SlotType → ℚ) :=
  (0 ≤ k .one ∧ k .one ≤ 1) ∧ (0 ≤ k .pass ∧ k .pass ≤ 2) ∧
    (0 ≤ k .away ∧ k .away ≤ if alt then 2 else 1) ∧ k .many=0

variable {y : Span} {s f u : ℚ} {k : SlotType → ℚ} {alt : Bool}

theorem allowed.cap (hk : allowed alt k) (t : SlotType) : 0 ≤ k t ∧ k t ≤ 2 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hk
  cases t
  · exact ⟨h₀.1,h₀.2.trans (by norm_num)⟩
  · exact h₁
  · exact ⟨h₂.1,h₂.2.trans (by split <;> norm_num)⟩
  rw [h₃]
  norm_num

theorem standard_ok (hs : 0 ≤ s) : allowed false (standard s) :=
  ⟨⟨le_min hs zero_le_one,min_le_right ..⟩,⟨le_min hs (by norm_num),min_le_right ..⟩,
    ⟨le_min hs zero_le_one,min_le_right ..⟩,rfl⟩

theorem short_ok (y : Span) (hs : 0 ≤ s) : allowed false (short y s) := by
  have ht := Stats.factor_range (y:=y.first) (mul_nonneg hs y.total_nonneg)
  exact ⟨ht,⟨mul_nonneg (by norm_num) ht.1,mul_le_of_le_one_right (by norm_num) ht.2⟩,ht,rfl⟩

theorem long_ok (y : Span) (hs : 0 ≤ s) : allowed true (long y s) := by
  have ht := Stats.factor_range (y:=y.alternative) (mul_nonneg hs y.total_nonneg)
  have hx := And.intro (mul_nonneg (by norm_num : (0:ℚ)≤2) ht.1)
    (mul_le_of_le_one_right (by norm_num : (0:ℚ)≤2) ht.2)
  exact ⟨ht,hx,hx,rfl⟩

theorem nominal (y : Span) (s : ℚ) : dot y (standard s)=y.standard s := by
  simp only [dot,standard,Stats.vector,Span.standard]
  ring

theorem short_sum (y : Span) (hs : 0 ≤ s) : dot y (short y s)=min (s*y.total) y.first := by
  have hy : 0 ≤ y.first := by unfold Span.first;linarith only [y.nonneg]
  rw [←Stats.factor_exact (mul_nonneg hs y.total_nonneg) hy]
  simp only [dot,short,Stats.vector,Span.first]
  ring

theorem long_sum (y : Span) (hs : 0 ≤ s) : dot y (long y s)=min (s*y.total) y.alternative := by
  have hy : 0 ≤ y.alternative := by unfold Span.alternative;linarith only [y.nonneg]
  rw [←Stats.factor_exact (mul_nonneg hs y.total_nonneg) hy]
  simp only [dot,long,Stats.vector,Span.alternative]
  ring

theorem ordinary_cap (y : Span) (hs : 0 ≤ s) :
    y.standard s ≤ min 2 s*y.total := by
  have h₁ := mul_le_mul_of_nonneg_right
    (min_le_min le_rfl (by norm_num : (1:ℚ)≤2) : min s 1 ≤ min s 2)
    (add_nonneg y.nonneg.1 y.nonneg.2.2.1)
  have h₂ := mul_nonneg (le_min hs (by norm_num : (0:ℚ)≤2)) y.nonneg.2.2.2
  rw [min_comm 2,Span.standard,Span.total]
  linarith only [h₁,h₂]

theorem full (y : Span) (hs : 0 ≤ s) (f : ℚ) (flex : Bool)
    (hl : flex=true → s < Cfg.r) :
    let alt := flex && takeAlt y s f
    allowed alt (tags y s f flex) ∧
    dot y (tags y s f flex)=income y s f flex ∧
    income y s f flex ≤ receipt y s f alt := by
  cases flex
  · exact ⟨standard_ok hs,nominal ..,ordinary_cap y hs⟩
  have hr : s ≤ 2 := (hl rfl).le.trans (by norm_num [Cfg.r])
  have hq := le_max_left (0:ℚ) (s-Cfg.R*f)
  simp only [income,tags,Span.bothWays,receipt,Bool.true_and,ite_true]
  by_cases hv : takeAlt y s f=true
  · have ht := of_decide_eq_true hv
    rw [ite_eq_left hv,ite_eq_left hv,max_eq_right ht.le,hv]
    exact ⟨long_ok y hq,long_sum y hq,min_le_left ..⟩
  have ht := le_of_not_gt (fun he => hv (decide_eq_true he))
  rw [ite_eq_right hv,ite_eq_right hv,max_eq_left ht,Bool.eq_false_iff.mpr hv,min_eq_right hr]
  exact ⟨short_ok y hs,short_sum y hs,min_le_left ..⟩

theorem gainG_eq (y : Span) (s f : ℚ) :
    y.gainG s f=max 0 (min ((s-f)*y.total-y.single) (2*(y.via+y.other))) := by
  unfold Span.gainG
  congr 2 <;> simp only [Span.dot,Rate.earlyG,Span.total,Bool.false_eq_true,ite_false,ite_true] <;> ring

theorem gainA_eq (y : Span) (f : ℚ) :
    y.gainA f=max 0 (y.via+y.other-y.single-f*y.total) := by
  unfold Span.gainA
  congr 1
  simp only [Span.dot,Rate.earlyA,Span.total]
  ring

theorem gainU_eq (y : Span) (f : ℚ) :
    y.gainU f=max 0 (2*y.via-(1+f)*y.total) := by
  unfold Span.gainU
  congr 1
  simp only [Span.dot,Rate.earlyU,Span.total]
  ring

theorem priority (y : Span) (hs : s<Cfg.r) (hg : 0 < y.gainG s f) :
    allowed true (long y (s-f)) ∧
    dot y (long y (s-f))=y.single+y.gainG s f ∧
    y.single+y.gainG s f + f*y.total ≤ min 2 s*y.total := by
  rw [gainG_eq] at hg ⊢
  have hv := (lt_max_iff.mp hg).resolve_left (lt_irrefl _)
  have h₁ := hv.trans_le (min_le_left ..)
  have h₂ : 0 < (s-f)*y.total := y.nonneg.1.trans_lt (sub_pos.mp h₁)
  have hsf : 0 ≤ s-f := (pos_of_mul_pos_left h₂ y.total_nonneg).le
  have hs' : s ≤ 2 := hs.le.trans (by norm_num [Cfg.r])
  rw [long_sum y hsf,max_eq_right hv.le,min_eq_right hs']
  refine ⟨long_ok y hsf,?_,?_⟩
  · unfold Span.alternative
    rw [←min_add_add_left]
    congr 1 <;> ring
  linarith only [min_le_left ((s-f)*y.total-y.single) (2*(y.via+y.other))]

end Dues
end
end R65.Supply.Pins
