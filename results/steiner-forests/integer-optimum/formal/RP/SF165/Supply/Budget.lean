import RP.SF165.Supply.Physical
import RP.SF165.Supply.Entitlement

/-! A selected first-name order can spend its leftover at the other
occurrences of that same name. The sum of those occurrences is bounded
on the complete ordinary history, before choosing any of them. -/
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
open R67.Era (Occ timesOf book at_book mem_times letter weight total)
variable {o : Occ V E}


namespace Batch
variable (a : Batch g P F h Y T s b full H)

theorem idle_eq (p : a.State) (I : Finset (Mask D))
    (hr : r ∈ T) (hu : U ∈ g.active r.old) (hs : silentOn H (word g U)) :
    (a.frame p).unused I U=a.idle p I U := by
  have hx := frozen a.clock hr hu
  let G := graph g P H
  let L := (a.frame p).goods I
  have he : G.crossingSet (material P a.carrier H \ L) (tag U) =
      add D (g.crossingSet (a.carrier \ a.realUse p I) (tag U)) := by
    have h₁ : G.crossingSet (material P a.carrier H \ L) (tag U) =
        G.crossingSet (material P a.carrier H) (tag U) \ L := by
      ext e
      simp only [R67.Net.crossingSet,mem_filter,mem_sdiff]
      tauto
    rw [h₁,crossings hx hs]
    ext e
    rcases e with e|d
    · simp only [mem_sdiff,paid_mem,R67.Net.crossingSet,mem_filter,realUse,
        ship,mem_toLeft,L]
      have hz : e ∈ P → g.jump (tag U) e = 0 := fun h => sub_eq_zero.mpr (hx e h)
      tauto
    simp only [mem_sdiff,aux_not_paid,false_and]
  exact (congrArg Finset.card he).trans (card_map _)

theorem unused_le (p : a.State) (I : Finset (Mask D)) (o : Occ V E) :
    (a.idle p I o.2 : ℚ) ≤ a.proceeds p I o :=
  le_add_of_nonneg_right (div_nonneg ((a.frame p).claim_bound ..).1 phys_pos.le)

theorem proceeds_nn (p : a.State) (I : Finset (Mask D)) (o : Occ V E) :
    0 ≤ a.proceeds p I o := (Nat.cast_nonneg _).trans (a.unused_le ..)

theorem covered (p : a.State) (hs : I ⊆ a.entries)
    (hm : a.Consistent p I) (ho : o ∈ book g T)
    (hi : letter g o ∈ a.entries) (hn : letter g o ∉ I)
    (ht : a.Eligible o.2) :
    a.slope o.2 / Cfg.phys ≤ a.proceeds p I o := by
  obtain ⟨hr,hu⟩ := at_book.mp ho
  have hx := a.loan p hs hm hr hu hi hn ht
  rw [a.idle_eq p I hr hu (a.quietRows _ hi)] at hx
  rw [proceeds,div_le_iff₀ phys_pos,add_mul,div_mul_cancel₀ _ phys_pos.ne',mul_comm _ Cfg.phys]
  exact hx

def margin (g : Net V E D) (P : Finset E) (h : History E) (full : Bool) (i : Mask D) :=
  if full then 0 else Pricing.fraction g P h i*g.publicTime P h i

def coupon (b : ListOf D) (full : Bool) (i j : Mask D) : ℚ :=
  if full then 0 else if i ≠ j ∧ j (b.packet i center) ≠ 0 then 1 else 0

def pooled (b : ListOf D) (full : Bool) (I : Finset (Mask D)) (j : Mask D) :=
  ∑ i ∈ I,coupon b full i j

omit [DecidableEq D] [QCode D] in
theorem coupon_nn (b : ListOf D) (full : Bool) (i j : Mask D) :
    0 ≤ coupon b full i j := by unfold coupon;split_ifs <;> norm_num
omit [DecidableEq D] [QCode D] in
theorem pooled_nn (b : ListOf D) (full : Bool) (I : Finset (Mask D)) (j : Mask D) :
    0 ≤ pooled b full I j := sum_nonneg fun _ _ => coupon_nn ..

theorem beyond (hi : i ∈ a.entries) (hp : full=false → a.preferred) :
    (∑ j ∈ g.labels P h,coupon b full i j * g.publicTime P h j) ≤ margin g P h full i := by
  cases full
  · have he := Pricing.other_mentions a.history (a.publicRow hi)
      (hp rfl _ hi) (a.law.marks _ (a.eligible hi) center)
    simpa [coupon,margin,ite_mul,←sum_filter] using he
  simp [coupon,margin]

theorem fractions (hs : I ⊆ a.entries) (hp : full=false → a.preferred) :
    (∑ j ∈ g.labels P h,pooled b full I j * g.publicTime P h j) ≤
    ∑ i ∈ I,margin g P h full i := by
  simp only [pooled,sum_mul]
  rw [sum_comm]
  exact sum_le_sum fun _ hi => a.beyond (hs hi) hp

def cashAt (p : a.State) (I : Finset (Mask D)) (o : Occ V E) :=
  a.proceeds p I o + pooled b full I (letter g o)

def wages (I : Finset (Mask D)) (i : Mask D) :=
  if i ∈ I then a.unit i*g.publicTime P h i-margin g P h full i else 0

def cashFor (p : a.State) (I : Finset (Mask D)) (i : Mask D) :=
  total (timesOf g T i) (a.cashAt p I) + a.wages I i

theorem cash_le (p : a.State) (hs : I ⊆ a.entries) (hp : full=false → a.preferred) :
    (∑ i ∈ g.labels P h,a.cashFor p I i) ≤ a.income p I := by
  have hI : (g.labels P h).filter (fun i => i ∈ I)=I := by
    ext i
    exact mem_filter.trans ⟨And.right,fun h => ⟨a.publicRow (hs h),h⟩⟩
  simp only [cashFor,sum_add_distrib,← total.split a.clock,wages,←sum_filter,hI]
  unfold cashAt income
  rw [total.add,total.row a.clock (pooled b full I),sum_sub_distrib]
  linarith only [a.fractions hs hp]

theorem cashAt_nn (p : a.State) (I : Finset (Mask D)) (o : Occ V E) :
    0 ≤ a.cashAt p I o :=
  add_nonneg (a.proceeds_nn ..) (pooled_nn ..)
theorem real_le (p : a.State) (I : Finset (Mask D)) (o : Occ V E) :
    a.proceeds p I o ≤ a.cashAt p I o := le_add_of_nonneg_right (pooled_nn ..)
theorem alone (p : a.State) (I : Finset (Mask D)) (o : Occ V E) :
    (a.idle p I o.2 : ℚ) ≤ a.cashAt p I o := (a.unused_le ..).trans (a.real_le ..)

end Batch
end
end R65.Supply.Pins
