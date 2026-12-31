import RP.SF165.Rate.Payment

/-! C18 four-column early-income accounting for one complete row. All choices
use the same row lengths. In particular the mode and the second-address test
are not reselected after seeing an individual column. -/
namespace R65.Rate
open Cfg

structure Span where
  single : ℚ
  via : ℚ
  other : ℚ
  wide : ℚ
  nonneg : 0 ≤ single ∧ 0 ≤ via ∧ 0 ≤ other ∧ 0 ≤ wide

namespace Span

def total (y : Span) := y.single + y.via + y.other + y.wide

def dot (y : Span) (f : Col → ℚ) :=
  y.single*f .single + y.via*f .via + y.other*f .other + y.wide*f .wide

theorem total_nonneg (y : Span) : 0 ≤ y.total := by
  unfold total
  linarith only [y.nonneg]

theorem dot_const (y : Span) (c : ℚ) : y.dot (fun _ => c) = c*y.total := by
  unfold dot total; ring
theorem dot_add (y : Span) (f g : Col → ℚ) :
    y.dot (fun i => f i+g i) = y.dot f + y.dot g := by unfold dot; ring
theorem dot_mul (y : Span) (a : ℚ) (g : Col → ℚ) :
    y.dot (fun i => a*g i) = a*y.dot g := by unfold dot; ring

theorem dot_lower (y : Span) (f : Col → ℚ) (h : ∀ c, -σ ≤ f c) :
    -σ*y.total ≤ y.dot f := by
  rw [← dot_const]
  unfold dot
  obtain ⟨h₁,h₂,h₃,h₄⟩ := y.nonneg
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h _) h₁)
    (mul_le_mul_of_nonneg_left (h _) h₂)) (mul_le_mul_of_nonneg_left (h _) h₃))
    (mul_le_mul_of_nonneg_left (h _) h₄)

def origin (y : Span) (s : ℚ) (A : Action) :=
  y.single*((r-s)*A.v-A.hazard) + (y.via+y.other)*(w-s*A.v) +
    y.wide*(w+C-s*A.v) + 2*(o-t)*y.other

def standard (y : Span) (s : ℚ) :=
  min s 1*(y.single+y.other) + min s 2*y.via

def first (y : Span) := y.single + 2*y.via + y.other
def alternative (y : Span) := y.single + 2*y.via + 2*y.other
def bothWays (y : Span) (s f : ℚ) :=
  max (min (s*y.total) y.first) (min (max 0 (s-R*f)*y.total) y.alternative)

def gainG (y : Span) (s f : ℚ) :=
  max 0 (min (y.dot (earlyG s f false)) (y.dot (earlyG s f true)))
def gainA (y : Span) (f : ℚ) := max 0 (y.dot (earlyA f))
def gainU (y : Span) (f : ℚ) := max 0 (y.dot (earlyU f))
def dualTime (y : Span) (s f : ℚ) :=
  β*y.gainG s f + active*y.gainA f +
    min ((t-active)*y.gainG s f) ((t-active)*y.gainA f+(o-t)*y.gainU f)

theorem dot_base (y : Span) (k : Kind) (s f : ℚ) (z : Action) :
    y.dot (earlyBase z.toSignal (contract k s f) z.toBody) = y.origin s z - z.D*y.total := by
  simp only [dot,earlyBase,origin,total,contract,guard]
  ring
theorem dot_standard (y : Span) (k : Kind) (s f : ℚ) :
    y.dot (ordinaryOffer (contract k s f)) = y.standard s := by
  simp only [dot,standard,ordinaryOffer,contract,guard]
  ring

theorem dot_mode0 (y : Span) (s : ℚ) : y.dot (flexibleOffer s 0) = s*y.total := by
  simp only [dot,total,flexibleOffer,ite_true]; ring
theorem dot_mode1 (y : Span) (s : ℚ) : y.dot (flexibleOffer s 1) = y.alternative := by
  simp [dot,alternative,flexibleOffer]; ring
theorem dot_mode2 (y : Span) (s : ℚ) : y.dot (flexibleOffer s 2) = y.first := by
  simp [dot,first,flexibleOffer]; ring

def fullSupported (y : Span) (s f g : ℚ) (mode : Fin 3) :=
  ∀ t, 0 ≤ t → t ≤ (if mode = 2 then g else 0) →
  (g-t)*y.dot (flexibleOffer s mode) + t*(s-R*f)*y.total ≤ g*y.bothWays s f

theorem supported (y : Span) (s f g : ℚ) (send : Bool) (hg : 0 ≤ g)
    (hx : send = false → g = 0) :
    ∃ mode, (send = true ∨ mode = 0) ∧ y.fullSupported s f g mode := by
  cases send
  · refine ⟨0,.inr rfl,?_⟩
    intro u hu hv
    have hz : u = 0 := le_antisymm (by simpa using hv) hu
    simp [hz,hx rfl]
  by_cases h : s*y.total ≤ y.first
  · refine ⟨0,.inr rfl,?_⟩
    intro u hu hv
    have hz : u = 0 := le_antisymm (by simpa using hv) hu
    rw [hz,sub_zero,zero_mul,zero_mul,add_zero,dot_mode0,bothWays,min_eq_left h]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hg
  by_cases h' : y.alternative ≤ max 0 (s-R*f)*y.total
  · refine ⟨1,.inl rfl,?_⟩
    intro u hu hv
    have hz : u = 0 := le_antisymm (by simpa using hv) hu
    rw [hz,sub_zero,zero_mul,zero_mul,add_zero,dot_mode1,bothWays,min_eq_right h']
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hg
  refine ⟨2,.inl rfl,?_⟩
  intro u hu hv
  have h₁ : y.first ≤ y.bothWays s f := by
    rw [bothWays,min_eq_right (le_of_not_ge h)]
    exact le_max_left _ _
  have h₂ : (s-R*f)*y.total ≤ y.bothWays s f := by
    rw [bothWays,min_eq_left (le_of_not_ge h')]
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) y.total_nonneg).trans (le_max_right _ _)
  have hm := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (show u ≤ g from hv))
  rw [dot_mode2]
  linarith only [hm,mul_le_mul_of_nonneg_left h₂ hu]

theorem weighted_bound {u r x X : ℚ} (hu : 0 ≤ u) (hr : u ≤ r) (hx : x ≤ X) (hX : 0 ≤ X) :
    u*x ≤ r*X :=
  (mul_le_mul_of_nonneg_left hx hu).trans (mul_le_mul_of_nonneg_right hr hX)

theorem timing (y : Span) (s f : ℚ) (g : Signal) (mode : Fin 3) :
    ∃ b : Branch, b.mode=mode ∧ ∀ l, within g b l →
      l.st*y.dot (earlyG s f b.second) + l.on*y.dot (earlyA f) + l.lift*y.dot (earlyU f) ≤
        y.dualTime s f := by
  have hG : ∃ j : Bool, y.dot (earlyG s f j) ≤ y.gainG s f := by
    by_cases he : y.dot (earlyG s f false) ≤ y.dot (earlyG s f true)
    · exact ⟨false,by rw [gainG,min_eq_left he]; exact le_max_right _ _⟩
    exact ⟨true,by rw [gainG,min_eq_right (le_of_not_ge he)]; exact le_max_right _ _⟩
  obtain ⟨j,hj⟩ := hG
  let t₁ := (t-active)*y.gainG s f
  let t₂ := (t-active)*y.gainA f+(o-t)*y.gainU f
  refine ⟨⟨decide (t₂ ≤ t₁),mode,j⟩,rfl,?_⟩
  intro l hl
  obtain ⟨_,_,hs,hs',ha,ha',hu,hu'⟩ := hl
  have h₁ := weighted_bound hs hs' hj (show 0 ≤ y.gainG s f from le_max_left _ _)
  have h₂ := weighted_bound ha ha' (show y.dot (earlyA f) ≤ y.gainA f from le_max_right _ _)
    (le_max_left _ _)
  have h₃ := weighted_bound hu hu' (show y.dot (earlyU f) ≤ y.gainU f from le_max_right _ _)
    (le_max_left _ _)
  unfold dualTime
  by_cases he : t₂ ≤ t₁
  · rw [min_eq_right he]
    simp only [decide_eq_true he,ite_true] at h₁ h₂ h₃
    linarith only [h₁,h₂,h₃]
  rw [min_eq_left (le_of_not_ge he)]
  simp only [decide_eq_false he,Bool.false_eq_true,ite_false] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃]

end Span
end R65.Rate
