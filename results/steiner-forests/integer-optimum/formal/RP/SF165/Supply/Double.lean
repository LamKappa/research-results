import RP.SF165.Supply.Run

/-! Two simultaneous occurrences of an unselected auxiliary name
pay for every actual double among them. When the auxiliary name is
held, each double pays directly for itself instead. -/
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

theorem double_fired (hi : i ∈ a.fired) (ho : o ∈ timesOf g R₀ i) :
    doubles g F o ≤ a.pay o := by
  unfold doubles
  split
  next hw =>
    by_cases hq : a.setup.quiet o.2
    · obtain ⟨hi₀,hd⟩ := mem_filter.mp hi
      have ht := a.setup.one_left hq (a.own hi₀ ho) sdiff_subset
        ((trueWidth hi₀ ho hw.le).trans hw) hd
      exact (Nat.one_le_cast.mpr ht).trans (a.pay_idle _)
    exact (by norm_num : (1:ℚ)≤2).trans (a.exempt (a.participants hi) ho hq)
  exact a.pay_nn _

theorem unheld (hi : i ∈ offered c J R s b) (hn : i ∉ a.fired)
    (ho : o ∈ timesOf g R₀ i) (hq : a.setup.quiet o.2)
    (hw : weight g F o=2)
    (hp : 0 < a.setup.idle (tree g P F J) o.2) : 2 ≤ a.pay o := by
  have hn' : Sum.inr (emit b i) ∉ a.setup.test :=
    fun h => hn (mem_filter.mpr ⟨hi,h⟩)
  have he := (a.setup.all_or_none hq (a.own hi ho) sdiff_subset
    ((trueWidth hi ho hw.le).trans hw) hn').resolve_left hp.ne'
  exact (show (2:ℚ)≤a.idle o by rw [idle,he];norm_num).trans (a.pay_idle _)

omit q₀ [QCode V] [QCode E] [QCode D] [DecidableEq D] [Fintype D] [Fintype V] [DecidableEq E] in
theorem double_limit (g : Net V E D) (F : Finset E) (o : Occ V E) :
    doubles g F o≤1 := by unfold doubles;split <;> norm_num

theorem first_double (hi : i ∈ offered c J R s b) (hn : i ∉ a.fired)
    (ho : o ∈ timesOf g R₀ i) (ho' : o' ∈ timesOf g R₀ i)
    (hs : o.1=o'.1) (hne : o.2 ≠ o'.2) (hw : weight g F o=2) :
    doubles g F o+doubles g F o' ≤ a.pay o+a.pay o' := by
  have hc : doubles g F o+doubles g F o' ≤2 :=
    (add_le_add (double_limit ..) (double_limit ..)).trans (by norm_num)
  have hx := a.pay_nn o
  have hy := a.pay_nn o'
  by_cases hq : a.setup.quiet o.2
  · by_cases hq' : a.setup.quiet o'.2
    · have hm := a.own hi ho
      have hm' := a.own hi ho'
      have h₁ := (mem_times.mp ho).1
      have h₂ := (mem_times.mp ho').1
      rcases a.setup.together c a.witness h₁ hq hm h₂ hq' hm' hs hne (a.owner hi)
          ((trueWidth hi ho hw.le).trans hw) with hp|hp
      · exact hc.trans (le_add_of_le_of_nonneg (a.unheld hi hn ho hq hw hp) hy)
      by_cases hw' : weight g F o'=2
      · exact hc.trans (le_add_of_nonneg_of_le hx (a.unheld hi hn ho' hq' hw' hp))
      rw [doubles,doubles,ite_eq_left hw,ite_eq_right hw',add_zero]
      exact le_add_of_nonneg_of_le hx ((Nat.one_le_cast.mpr hp).trans (a.pay_idle _))
    exact hc.trans (le_add_of_nonneg_of_le hx (a.exempt hi ho' hq'))
  exact hc.trans (le_add_of_le_of_nonneg (a.exempt hi ho hq) hy)

theorem double_pair (hi : i ∈ offered c J R s b) (hn : i ∉ a.fired)
    (ho : o ∈ timesOf g R₀ i) (ho' : o' ∈ timesOf g R₀ i)
    (hs : o.1=o'.1) (hne : o.2 ≠ o'.2) :
    doubles g F o+doubles g F o' ≤ a.pay o+a.pay o' := by
  by_cases hw : weight g F o=2
  · exact a.first_double hi hn ho ho' hs hne hw
  by_cases hw' : weight g F o'=2
  · rw [add_comm,add_comm (a.pay o)]
    exact a.first_double hi hn ho' ho hs.symm hne.symm hw'
  rw [doubles,doubles,ite_eq_right hw,ite_eq_right hw',add_zero]
  exact add_nonneg (a.pay_nn _) (a.pay_nn _)

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] q₀ in
theorem on_time (hr : r ∈ R₀) (hu : U ∈ showing g r i) : (⟨r,U⟩ : Occ V E) ∈ timesOf g R₀ i := by
  obtain ⟨hu,hx⟩ := mem_filter.mp hu
  exact mem_times.mpr ⟨at_book.mpr ⟨hr,hu⟩,hx⟩

theorem local_proceeds (hi : i ∈ offered c J R s b) (hn : i ∉ a.fired) (hr : r ∈ R₀) :
    (∑ U ∈ showing g r i,doubles g F ⟨r,U⟩)+events g r i ≤
      (∑ U ∈ showing g r i,a.pay ⟨r,U⟩) +
        (if r.finish ≤ g.lastVisit P h i then 2 else 0) := by
  rcases (showing g r i).eq_empty_or_nonempty with he|he
  · rw [events,he,sum_empty,sum_empty,card_empty,Nat.cast_zero]
    split <;> norm_num
  obtain ⟨U,hU⟩ := he
  obtain ⟨hu,hx⟩ := mem_filter.mp hU
  have ht : r.finish ≤ g.lastVisit P h i := hx ▸ Era.late_bound c.clock c.history hr hu
  rw [ite_eq_left ht]
  have h₂ : (showing g r i).card ≤ 2 := by
    have hw := Era.at_most g r (a.activeBit hi)
    unfold events at hw
    exact_mod_cast hw
  have h₁ := card_pos.mpr (show (showing g r i).Nonempty from ⟨U,hU⟩)
  unfold events
  rcases (show (showing g r i).card=1 ∨ (showing g r i).card=2 by omega) with h|h
  · obtain ⟨V',he⟩ := card_eq_one.mp h
    rw [h,he,sum_singleton,sum_singleton,Nat.cast_one]
    linarith only [a.pay_nn ⟨r,V'⟩,double_limit g F ⟨r,V'⟩]
  obtain ⟨V',W',hne,he⟩ := card_eq_two.mp h
  have hp : V' ∈ showing g r i := by rw [he];simp
  have hq : W' ∈ showing g r i := by rw [he];simp
  rw [h,he,sum_pair hne,sum_pair hne,Nat.cast_ofNat]
  exact add_le_add (a.double_pair hi hn (on_time hr hp) (on_time hr hq) rfl hne) le_rfl

end Run
end
end R65.Supply.Activation
