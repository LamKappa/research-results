import RP.SF165.Supply.Payout
import RP.SF165.Rate.SpanValues

/-! The ordinary two-mode value, the first-name increment, and the
no-offer double allowance are supported for every final selected set. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word sumOver sums nonnegative_sum frozen residual_price label_bill)
open R67.Net (tag)
open R65.Supply.Transport (Trace Frame)
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F A W : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {U J : Finset V} {x v z : V} {e : E} {d : D} {r : Era V E}
    {i j : Mask D} {I B S : Finset (Mask D)} {Y₀ : Finset (V × V)}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D} {full : Bool}

open R67.Era (Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub profile profile_total classify)
open R67.Era.Season (Scene timely)
variable [q₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {L : Finset E} {α : Mask D → Bool} {z₀ : Finset V → ℚ} {o : Occ V E}

open R67.Era (count parent_part)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)

variable {a : Batch g P F h Y T s b full H}

namespace Credit
variable {p : a.State} (u : Credit c J R a p I)
include u


theorem released (hi : i ∈ young c J)
    (_hn : i ∉ a.entries) (hf : full=false → enter c R s i)
    (hdrop : ¬(silentOn R i ∧ silentOn H i)) :
    dues c R s full i ≤ u.amount i := by
  have hi' := mem_filter.mp hi
  have hs : {i} ⊆ g.labels P h := singleton_subset_iff.mpr hi'.1
  rw [←charge_sum c a.market hs hf (mem_singleton_self i)]
  apply le_add_of_le_of_nonneg _ (u.wages_nn _)
  apply total.le
  intro o ho
  obtain ⟨hb,hl⟩ := mem_times.mp ho
  have hx : ¬(avoids g R o.2 ∧ avoids g H o.2) := by
    intro h
    apply hdrop
    rw [←hl]
    exact ⟨h.1.silent,h.2.silent⟩
  have ht := (charge_ok (full:=full) (R:=R) c a.market hs
    (fun _ hv => (mem_singleton.mp hv).symm ▸ hf) o.2).2
  exact (div_le_iff₀ phys_pos).mpr (ht.trans (phys_half.symm.le.trans
    (mul_le_mul_of_nonneg_right (u.limit hb (pure_lost (hl.symm ▸ hi'.2)) hx) phys_pos.le)))

theorem full_row (hf : full=true) (hi : i ∈ young c J)
    (hw : silentOn R i → silentOn H i → i ∈ a.entries) :
    fullDues c R s i ≤ u.amount i := by
  have h : fullDues c R s i=dues c R s full i := by rw [dues,ite_eq_left hf]
  rw [h]
  by_cases hn : i ∈ a.entries
  · exact u.supported hn
  exact u.released hi hn (fun h => by rw [hf] at h;contradiction) (fun ht => hn (hw ht.1 ht.2))

theorem protected_single (hi : c.early i J)
    (hn : ∀ j ∈ a.entries,∀ k,i (b.packet j k)=0) :
    (span c R i).single ≤ u.amount i := by
  rw [span_one]
  apply le_add_of_le_of_nonneg _ (u.wages_nn _)
  apply total.le
  intro o ho
  obtain ⟨hb,hl⟩ := mem_times.mp ho
  split
  next hw =>
    have ht := at_book.mp hb
    have he : c.early (letter g o) J := hl.symm ▸ hi
    have hq := same_width c ht.1 ht.2 he.1 (hw.le.trans (by decide))
    by_cases hx : avoids g R o.2 ∧ avoids g H o.2
    · have hz : weight g a.carrier o=1 := u.owner.symm ▸ hq.trans hw
      exact (a.untouched p u.sub (u.free _ hx.1) hx.2.silent hb hz
        (fun j hj k => by rw [hl];exact hn _ hj k)).trans (le_add_of_nonneg_right (extra_nn ..))
    exact (show (1:ℚ) ≤2 by norm_num).trans (u.limit hb (pure_lost he) hx)
  exact u.value_nn _

theorem priority (hf : full=false) (hi : i ∈ young c J) (Q : Prop)
    (hq : Q → flexible g P h s i)
    (hw : Q → 0 < G c R s i → silentOn R i → silentOn H i → i ∈ a.entries) :
    (span c R i).single+(if Q then G c R s i else 0) ≤ u.amount i := by
  have hz : (span c R i).single+G c R s i=dues c R s full i := by
    rw [dues,ite_eq_right (Bool.eq_false_iff.mp hf)]
  by_cases he : i ∈ a.entries
  · refine le_trans (add_le_add le_rfl ?_) (hz.trans_le (u.supported he))
    split
    · exact le_rfl
    exact (Rate.Span.G_bound ..).1
  have ht := u.pay_single hf (mem_filter.mp hi).2 fun h => he (u.sub h)
  split
  next h =>
    by_cases hp : 0 < G c R s i
    · rw [hz]
      exact u.released hi he (fun _ => ⟨hq h,hp⟩) (fun h₀ => he (hw h hp h₀.1 h₀.2))
    exact (add_le_of_nonpos_right (le_of_not_gt hp)).trans ht
  rw [add_zero]
  exact ht

theorem untouched_crossings
    (h : a.realUse p I ⊆ support F c.paths R)
    (ho : o ∈ book g T) (hh : c.early (letter g o) J)
    (hw : weight g F o=2) (hz : weight g (support F c.paths R) o=0) :
    2 ≤ u.value o := by
  have h₀ := at_book.mp ho
  have h₁ := (same_width c h₀.1 h₀.2 hh.1 hw.le).trans hw
  have hm : g.crossingSet a.carrier (tag o.2) ⊆
      g.crossingSet (a.carrier \ a.realUse p I) (tag o.2) := by
    intro e he
    obtain ⟨he,hj⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,?_⟩,hj⟩
    intro hv
    have ht : 0 < weight g (support F c.paths R) o := card_pos.mpr
      ⟨_,mem_filter.mpr ⟨h hv,hj⟩⟩
    exact ht.ne hz.symm
  have hx : 2≤a.idle p I o.2 :=
    (show g.width a.carrier (tag o.2)=2 from u.owner.symm ▸ h₁).symm.trans_le (card_le_card hm)
  exact (show (2:ℚ) ≤ a.idle p I o.2 by exact_mod_cast hx).trans (u.idle o)

theorem resting (hf : full=false) (hi : c.early i J) (hn : i ∉ I)
    (h : a.realUse p I ⊆ support F c.paths R) :
    (span c R i).single+2*(span c R i).other ≤ u.amount i := by
  rw [span_one,span_other,←total.scale,←total.add]
  apply le_add_of_le_of_nonneg _ (u.wages_nn _)
  apply total.le
  intro o ho
  obtain ⟨hb,hl⟩ := mem_times.mp ho
  have ht := at_book.mp hb
  have he : c.early (letter g o) J := hl.symm ▸ hi
  by_cases hs : weight g F o=1
  · have hq := same_width c ht.1 ht.2 he.1 (hs.le.trans (by decide))
    simpa [hs] using u.priority_one hf hb (pure_lost he) (hl.symm ▸ hn) (hq.trans hs)
  rw [ite_eq_right hs,zero_add]
  split
  next h₂ => simpa only [mul_one] using u.untouched_crossings h hb he h₂.1 h₂.2
  rw [mul_zero]
  exact u.value_nn _


end Credit
end
end R65.Supply.Pins
