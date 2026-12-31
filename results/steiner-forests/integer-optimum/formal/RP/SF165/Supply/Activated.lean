import RP.SF165.Supply.Run

/-! Original accounting for a sparse activation. A removed auxiliary
edge never pays any real crossing. When one is used, its prior share of
other exposures is transferred exactly once over the whole interval. -/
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

open Pins.Batch (coupon pooled coupon_nn pooled_nn)

def debit (i : Mask D) :=
  if i ∈ a.fired then Pricing.fraction g P h i*g.publicTime P h i else 0

def income (o : Occ V E) := a.pay o+pooled b false a.fired (letter g o)

theorem min_pay (o : Occ V E) : a.pay o ≤ a.income o :=
  le_add_of_nonneg_right (pooled_nn ..)

theorem income_nn (o : Occ V E) : 0 ≤ a.income o :=
  (a.pay_nn _).trans (a.min_pay _)

theorem main_cost (r : Era V E) :
    (∑ U ∈ g.active r.old,a.extra ⟨r,U⟩*r.len) ≤
      16*(R.card:ℚ)*(if c.cap J < Era.count g P F r J then r.len else 0) := by
  let test (U : Finset V) :=
    c.cap J < Era.count g P F r J ∧ ¬a.setup.quiet U
  let M := (g.active r.old).filter test
  have hs : M ⊆ a.setup.nodes.image (g.block r.old) := by
    intro U hu
    obtain ⟨hu,_,he⟩ := mem_filter.mp hu
    obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp he
    exact mem_image.mpr ⟨x,hx',((g.eq_of_in_part (parent_part hu) x).mp hx).symm⟩
  have hv : M.card ≤ 8*R.card :=
    (card_le_card hs).trans (card_image_le.trans a.setup.node_count)
  have hx : (M.card:ℚ) ≤ 8*(R.card:ℚ) := by exact_mod_cast hv
  change (∑ U ∈ g.active r.old,(if test U then (2:ℚ) else 0)*r.len) ≤ _
  rw [←sum_mul,←sum_filter,sum_const,nsmul_eq_mul]
  split
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx (by norm_num)) r.pos.le).trans_eq
      (by ring)
  next hn =>
    have he : M=∅ := eq_empty_of_forall_notMem (fun _ h => hn (mem_filter.mp h).2.1)
    simp [show (g.active r.old).filter test=∅ from he]

theorem emergency :
    total (book g R₀) a.extra ≤ 400*Era.charge g P F R₀ J (c.cap J) := by
  rw [total.over]
  apply le_trans (sum_le_sum fun r _ => a.main_cost r)
  rw [←mul_sum,←c.previous_sum,←mul_assoc]
  have he : (R.card:ℚ) ≤ 25*(c.cap J:ℚ) := by exact_mod_cast a.small
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show (∑ r ∈ R₀, if c.cap J < Era.count g P F r J then r.len else 0) ≤
      c.previous J from by rw [Scene.previous,sum_filter])
      (show (0:ℚ)≤400*c.cap J by positivity))
  apply mul_le_mul_of_nonneg_right (by linarith only [he])
  exact sum_nonneg fun r _ => by split <;> first | exact r.pos.le | exact le_rfl

theorem recovery (hi : i ∈ a.fired) :
    (∑ j ∈ g.labels P h,coupon b false i j * g.publicTime P h j) ≤
      Pricing.fraction g P h i*g.publicTime P h i := by
  have hp := a.participants hi
  have he := Pricing.other_mentions a.prices.history (atLabel hp)
    (membership.mp hp).1.2.2.1 (a.activeBit hp)
  simpa [coupon,emit,ite_mul,←sum_filter] using! he

theorem benefits :
    total (book g R₀) a.income ≤ total (book g R₀) a.pay +
      ∑ i ∈ g.labels P h,a.debit i := by
  unfold income
  rw [total.add,total.row c.clock (pooled b false a.fired)]
  apply add_le_add le_rfl
  have hs : (g.labels P h).filter (fun i => i ∈ a.fired)=a.fired := by
    ext i
    exact mem_filter.trans ⟨And.right,fun h => ⟨atLabel (a.participants h),h⟩⟩
  simp only [pooled,sum_mul,debit,←sum_filter,hs]
  rw [sum_comm]
  exact sum_le_sum fun _ hi => a.recovery hi

theorem single_paid (ho : o ∈ book g R₀) (he : foreign c J (letter g o))
    (hn : letter g o ∉ a.fired) (hw : weight g (tree g P F J) o=1) : 1≤a.income o := by
  by_cases hx : a.setup.quiet o.2
  · by_cases hf : 0 < a.setup.idle (tree g P F J) o.2
    · exact (Nat.one_le_cast.mpr hf).trans ((a.pay_idle _).trans (a.min_pay _))
    have ht := a.setup.balance (A:=tree g P F J) sdiff_subset o.2
    rw [Nat.eq_zero_of_le_zero (le_of_not_gt hf),zero_add] at ht
    have hp := Era.frozen c.clock (at_book.mp ho).1 (at_book.mp ho).2
    obtain ⟨d,hd,hm,hd'⟩ := a.setup.triggered hx hp (ht.trans hw)
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    have h₁ : i ∈ a.fired := mem_filter.mpr ⟨hi,hm⟩
    have hne : i ≠ letter g o := fun he => hn (he ▸ h₁)
    apply le_add_of_nonneg_of_le (a.pay_nn _)
    apply le_trans _ (single_le_sum (f:=fun i => coupon b false i (letter g o))
      (fun _ _ => coupon_nn ..) h₁)
    change 1 ≤ (if false=true then 0 else if i≠letter g o ∧ letter g o (emit b i)≠0 then (1:ℚ) else 0)
    rw [ite_eq_right Bool.false_ne_true,ite_eq_left ⟨hne,hd'⟩]
  exact (by norm_num : (1:ℚ)≤2).trans ((a.early ho he hx).trans (a.min_pay _))

theorem saved (o : Occ V E) : (weight g Z o:ℚ) ≤ a.income o := by
  apply le_trans _ ((a.pay_idle _).trans (a.min_pay _))
  apply Nat.cast_le.mpr
  exact R67.Net.width_mono (fun _ he => mem_sdiff.mpr ⟨a.reserved he,
    fun h => (mem_sdiff.mp (a.setup.chosen_sub h)).2 he⟩) _

theorem funds (h₀ : Rejects g P h Cfg.phys (awards g P h s τ) Grades.seats) :
    Pins.gross g P h s B + total (book g R₀) a.pay ≤
      g.bill (tree g P F J) + 400*Era.charge g P F R₀ J (c.cap J) + B.card*τ/Cfg.phys := by
  have hc := h₀.cut a.named a.rank a.setup.reads
  have hb : (∑ i ∈ B,(Cfg.phys*(s i*g.publicTime P h i)-τ)) ≤ ∑ i ∈ B,awards g P h s τ i := by
    refine sum_le_sum fun _ _ => ?_
    rw [←mul_assoc]
    exact le_max_right ..
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hb
  have hq := hb.trans hc
  have hx := g.bill_diff (a.setup.chosen_sub.trans sdiff_subset)
  have he : total (book g R₀) a.idle ≤ g.bill (tree g P F J \ a.setup.chosen) := by
    rw [total.over]
    exact Era.residual_price c.clock c.history _
  unfold pay Pins.gross
  rw [total.add]
  unfold Cfg.phys at *
  linarith only [hq,hx,he,a.emergency]

end Run
end
end R65.Supply.Activation
