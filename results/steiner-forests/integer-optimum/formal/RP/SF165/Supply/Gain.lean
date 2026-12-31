import RP.SF165.Supply.Double
import RP.SF165.Supply.Activated

/-! The same f_i y_i can cover a missing singleton interval or keep
the other people naming a used temporary edge whole, but is not
credited in both places. -/
namespace R65.Supply.Activation
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Net (tag)
open scoped Classical

open R65.Supply.Pins (Task Material material graph ship add Identifies)
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E]
    [DecidableEq D] [Fintype D] [QCode V] [QCode D] [QCode E]
    {g : Net V E D} {P F A W Z L : Finset E} {B : Finset (Mask D)}
    {R H : Finset D} {X J U : Finset V} {T K C K₀ : Finset (Material E D)}
    {e f : Material E D} {d : D} {x y : V} {m l : V → Bit} {z z' i j : Mask D}

open R67.Era (word Occ book at_book parent_part owners owner_iff tree tree_sub
  letter weight total timesOf mem_times showing events)
open R67.Era.Season (Scene)
open R65.Supply.Pins (Witnessed)
open R65.Supply.Transport (side)
variable {R₀ : Finset (Era V E)} {h : History E} {Y : ℚ}
    {o o' : Occ V E} {r : Era V E} [q₀ : R67.Era.Season.Precision]
    {c : Scene g P F h Y R₀} {U' : Finset V}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D}

open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)
open R65.Supply.Pins (Relay clients live span gapA silentOn singles doubles)

namespace Run
variable (a : Run c J R s b B Z)

theorem single_loss (hi : i ∈ offered c J R s b) (hn : i ∉ a.fired) :
    (span c R i).via+(span c R i).other ≤
      total (timesOf g R₀ i) a.pay + Pricing.fraction g P h i*g.publicTime P h i := by
  have hm := sum_le_sum (s:=R₀) fun r hr =>
    mul_le_mul_of_nonneg_right (a.local_proceeds hi hn hr) r.pos.le
  simp only [add_mul,sum_add_distrib] at hm
  rw [←Pins.occurrences,←Era.use_time c.clock,←Pins.occurrences] at hm
  rw [Pricing.exposure_time (atLabel hi) (membership.mp hi).1.2.2.1]
  have h₁ := Era.time_prefix c.clock (R67.Net.endpoint_pos c.history (atLabel hi)).le
  rw [Pins.double_sum c R] at hm
  simp only [ite_mul,zero_mul,←sum_filter,←mul_sum] at hm
  linarith only [hm,h₁]

theorem present (hi : i ∈ offered c J R s b) :
    (span c R i).single+gapA c R i+a.debit i ≤ total (timesOf g R₀ i) a.income := by
  have hg := (membership.mp hi).2.1
  unfold gapA at hg ⊢
  rw [Rate.Span.A_eq] at hg ⊢
  rw [max_eq_right ((lt_max_iff.mp hg).resolve_left (lt_irrefl _)).le,Pins.span_time]
  apply le_trans _ (total.le (A:=timesOf g R₀ i) (fun o _ => a.min_pay o))
  unfold debit
  split
  next hf =>
    have he := total.le (A:=timesOf g R₀ i) (fun _ ho => a.double_fired hf ho)
    rw [Pins.double_sum c R] at he
    linarith only [he]
  next hn =>
    linarith only [a.single_loss hi hn]

theorem uninvited (hi : i ∈ young c J) (hn : i ∉ offered c J R s b) :
    (span c R i).single ≤ total (timesOf g R₀ i) a.income := by
  rw [Pins.span_one]
  apply total.le
  intro o ho
  obtain ⟨hb,hl⟩ := mem_times.mp ho
  split
  next hw =>
    have ht := at_book.mp hb
    have he : c.early (letter g o) J := hl.symm ▸ (mem_filter.mp hi).2
    have h₁ := Pins.same_width c ht.1 ht.2 he.1 (hw.le.trans (by decide))
    exact a.single_paid hb (pure_lost he) (fun h => hn (hl ▸ a.participants h)) (h₁.trans hw)
  exact a.income_nn _

theorem excluded (hi : i ∈ young c J) (hn : ¬silentOn R i) :
    (span c R i).single+gapA c R i ≤ total (timesOf g R₀ i) a.income := by
  have h₁ := (span c R i).A_bound (Pricing.exposure_fraction c.history (mem_filter.mp hi).1).1
  have h₂ : (span c R i).single+gapA c R i ≤ 1*g.publicTime P h i := by
    rw [one_mul,←Pins.span_time c R]
    unfold Rate.Span.total gapA
    linarith only [h₁.2,(span c R i).nonneg.2.2.2]
  apply h₂.trans
  rw [←total.amount c.clock]
  apply total.le
  intro o ho
  obtain ⟨hb,hl⟩ := mem_times.mp ho
  have he := pure_lost (hl.symm ▸ (mem_filter.mp hi).2 : c.early (letter g o) J)
  have hx : ¬a.setup.quiet o.2 := fun h => hn (hl ▸ (a.setup.avoiding h).silent)
  exact (by norm_num : (1:ℚ)≤2).trans ((a.early hb he hx).trans (a.min_pay _))

theorem earnings (hi : i ∈ young c J) :
    (span c R i).single+(if live g P h s b i then gapA c R i else 0)+
      a.debit i ≤ total (timesOf g R₀ i) a.income := by
  by_cases hn : i ∈ offered c J R s b
  · rw [ite_eq_left (membership.mp hn).1.2]
    exact a.present hn
  rw [debit,ite_eq_right (fun h => hn (a.participants h)),add_zero]
  split
  next hv =>
    by_cases hp : 0<gapA c R i
    · exact a.excluded hi fun h => hn (membership.mpr ⟨⟨hi,hv⟩,hp,h⟩)
    exact (add_le_of_nonpos_right (le_of_not_gt hp)).trans (a.uninvited hi hn)
  rw [add_zero];exact a.uninvited hi hn

theorem accumulated (w : Occ V E → ℚ) (hw : Pins.Elsewhere c J w)
    (hz : Pins.Held g Z R₀ w) :
    total (book g R₀) w + Pins.singlesDue c J R + Pins.onlyA c J R s b ≤ total (book g R₀) a.pay := by
  apply le_of_add_le_add_right
  apply le_trans _ a.benefits
  rw [Pins.singlesDue,Pins.onlyA,slack,←add_assoc,←total.add,total.split c.clock,
    total.split c.clock (a.income),young,sum_filter,sum_filter,←sum_add_distrib,
    ←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases he : c.early i J
  · rw [ite_eq_left he,ite_eq_left he]
    have hh : total (timesOf g R₀ i) (fun o => w o+waiting c J o)=0 := by
      apply sum_eq_zero
      intro o ho
      obtain ⟨hb,hl⟩ := mem_times.mp ho
      have hy : c.early (letter g o) J := hl.symm ▸ he
      have h₀ : ¬stranded c J o := by
        intro h
        have hz := h.2.1
        rw [hy.1,card_singleton] at hz
        exact lt_irrefl _ hz
      simp [hw _ hb (.inl hy),waiting,h₀]
    rw [hh,zero_add]
    exact a.earnings (mem_filter.mpr ⟨hi,he⟩)
  have hn : i ∉ a.fired := fun h => he (mem_filter.mp (membership.mp (a.participants h)).1.1).2
  rw [ite_eq_right he,ite_eq_right he,debit,ite_eq_right hn,add_zero,add_zero,add_zero]
  apply total.le
  intro o ho
  obtain ⟨hb,hl⟩ := mem_times.mp ho
  unfold waiting
  split
  next hv =>
    rw [hw _ hb (.inr hv),zero_add]
    exact a.single_paid hb hv.1 (hl.symm ▸ hn) hv.2.2
  rw [add_zero]
  exact (hz o hb).trans (a.saved _)

end Run
end
end R65.Supply.Activation
