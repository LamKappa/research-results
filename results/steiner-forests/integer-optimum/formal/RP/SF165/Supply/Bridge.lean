import RP.SF165.Supply.Account
import RP.SF165.Rate.Early
import RP.SF167.SingleChair

/-! Identify each early row in the aggregated physical bill with
the actual ordinary or flexible monetary contract on that same row. -/
namespace R65.Supply.Period
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene (Partition together)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)
open R65.Supply.Pins (Ordinary Credit Denied span fullDues capital purse gross)
open scoped Classical

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o : Occ V E} {d : D}
    {i j : Mask D} {I B S : Finset (Mask D)}
    {s : Mask D → ℚ} {τ v : ℚ} {b : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {Q : Partition V}
    {z : Mask D → Rate.Action} {O : Finset (Finset V)}

open R67.Era.Season.Scene.Brief (withinOwners switchable add_private incomeKnown)
open R67.Era.Season.Scene (bi_cost)
open R67.Era.Docket (Grouped)
variable {X : Finset (Finset V)} {b₀ : Mask D → ℚ} {W κ : Finset V → ℚ}

open Pins (firstDue singlesDue raised doubleDue later wallet gainBoth)
variable [Fintype E] [Nonempty V] [Nonempty D]
    {Z : Finset (TrialID V E)} {r : Finset V → D}
    {B₀ : Finset V → Stop.Crown V} {key : Mask D → D}
    {e : Finset V → ℚ}

open Ledger (Round Registers stage activeTime passive specialPay)
open R67.Era.Season.Scene.Brief (one_floor width_positive)

section
omit [Fintype E] [Nonempty V] [Nonempty D] [QCode V] [QCode E] [QCode D]

omit prec₀ [DecidableEq D] in
theorem can_select (g : Net V E D) (P : Finset E) (h : History E)
    (s : Mask D → ℚ) (b : ListOf D) (i : Mask D) :
    Rate.flexible (Ledger.kind g P h s i) (Ledger.missing b i)=true ↔ Pins.live g P h s b i := by
  unfold Ledger.kind Ledger.missing Rate.flexible Rate.classify Pins.live flexible
  cases Pricing.priority g P h i <;> split_ifs <;> simp_all

theorem physical_rate (hz : Ledger.Pays g P h b s z) (c : Scene g P F h Y T)
    (R : Finset D) (hi : i ∈ g.labels P h) :
    (z i).D*(span c R i).total ≤
      (span c R i).origin (s i) (z i)+(z i).allow*fullDues c R s i+
        (if Pins.live g P h s b i then
          (span c R i).dualTime (s i) (Pricing.fraction g P h i) else 0)+Cfg.σ*(span c R i).total := by
  have hm := hz.money i hi
  by_cases ht : Pins.live g P h s b i
  · have hh := hm.flexible_row ((can_select ..).mpr ht) (span c R i)
    simpa only [fullDues,Pins.Dues.income,Pins.flex,ht,decide_eq_true ht.2,ite_true] using hh
  have hh := hm.ordinary_row (Bool.eq_false_iff.mpr (mt (can_select ..).mp ht)) (span c R i)
  rw [ite_eq_right ht,add_zero]
  by_cases hf : flexible g P h s i
  · have h₀ : i ∉ b.enabled := fun h => ht ⟨h,hf⟩
    obtain ⟨_,_,_,_,_,_,_,ha⟩ := hm.authorize
    have he := ha (by simp [Ledger.missing,h₀])
    simpa only [he,zero_mul] using hh
  simpa only [fullDues,Pins.Dues.income,Pins.flex,decide_eq_false hf,Bool.false_eq_true,ite_false]
    using hh

omit [DecidableEq D] in
theorem source_fee (c : Scene g P F h Y T) (R : Finset D) (i : Mask D) :
    (-1)*(span c R i).single+Cfg.w*((span c R i).via+(span c R i).other)+
      (Cfg.w+Rate.C)*(span c R i).wide ≤
    total (timesOf g T i) (fun o => Ledger.weightFee (weight g F o)) := by
  let k := Price.Stats.vector (-1) Cfg.w Cfg.w (Cfg.w+Rate.C)
  have he := Pins.span_dot c R i k
  refine le_trans (le_of_eq ?_) (total.le (f:=fun o => k (Pins.column c R o.2)) ?_)
  · rw [he]
    simp only [k,Pins.Dues.dot,Price.Stats.vector]
    ring
  intro o ho
  have h₀ := width_positive c (mem_times.mp ho).1
  simp only [k,Pins.column,Era.classify]
  change 0 < g.width F (R67.Net.tag o.2) at h₀
  change _ ≤ Ledger.weightFee (g.width F (R67.Net.tag o.2))
  generalize g.width F (R67.Net.tag o.2)=n at h₀ ⊢
  rcases (by omega : n=1 ∨ n=2 ∨ 3≤n) with h₁|h₁|h₁
  · subst n;norm_num [Price.Stats.vector,Ledger.weightFee,Rate.C,Cfg.w]
  · subst n;split_ifs <;> first | contradiction | norm_num [Price.Stats.vector,Ledger.weightFee,Rate.C,Cfg.w]
  simp only [ite_eq_right (show n≠1 by omega),ite_eq_right (show n≠2 by omega),
    Price.Stats.vector,Ledger.weightFee]
  have hn : (3:ℚ)≤n := by exact_mod_cast h₁
  have hx := mul_le_mul_of_nonneg_right hn (show 0≤Rate.C by norm_num [Rate.C,Cfg.w])
  linarith only [hx]

omit [DecidableEq D] in
theorem no_anchor (hi : c.early i J) (Q : Partition V) (s : Mask D → ℚ) (e : Finset V → ℚ) :
    Ledger.anchor c Q s e i=0 := by
  have hn := Ledger.Role.prior_weak (c:=c) (i:=i) ⟨J,hi⟩
  have hq (Q : Partition V) : i ∉ withinOwners c Q := fun h => hn (mem_filter.mp h).2.1
  have hh : ¬switchable c i := by
    rintro ⟨_,_,K,hK,h⟩
    have he : K=J := mem_singleton.mp (hi.1 ▸ hK)
    exact (pure_lost hi).2 (he ▸ h)
  simp only [Ledger.anchor,Ledger.reroute,ite_eq_right (hq _),ite_eq_right hh,mul_zero,add_zero]
end

omit [Nonempty D] [Nonempty V] in
theorem early_floor (u : Round c Z B₀ key b s τ z) (Q : Partition V)
    (R : Finset D) (hi : i ∈ young c J) :
    -Cfg.σ*g.publicTime P h i ≤
      Ledger.background c key b s z Q i + earlyCash c R s b z i := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
  have he := physical_rate u.terms c R h₁
  have hv := source_fee c R i
  have hx : (span c R i).single ≤ Era.flatRate g P F T key i := by
    rw [Pins.span_one]
    exact one_floor key g P F T i
  have hne := (u.terms.money _ h₁).range
  have h₃ := mul_le_mul_of_nonneg_left hx (mul_nonneg Cfg.r_pos.le (hne.1.trans hne.2.1))
  have hp : Ledger.Role.truePrice c b i (z i)=(z i).D := by
    have ht : Ledger.Role.prior c i := ⟨_,h₂⟩
    have hf : ¬Ledger.Role.funded c b i := fun h => Ledger.Role.prior_weak ht h.1
    rw [Ledger.Role.truePrice,ite_eq_right hf,ite_eq_left ht]
  rw [Ledger.background,hp,no_anchor h₂,←Pins.span_time c R]
  unfold earlyCash
  unfold Rate.Span.origin Rate.Span.total at *
  linarith only [he,hv,h₃]

end
end R65.Supply.Period
