import RP.SF165.Supply.Flow

/-! End of the physical transportation proof. At the last application
only the unspent initial funds on the actual purchased support and one
extra ε times the component price are needed. -/
namespace R65.Supply.Transport
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_one pack_pos prec prec_pos prec_eq ε p p_pos
open R67.Era (word sumOver sums nonnegative_sum)
open R67.Net (tag)
open scoped Classical
variable {V E D E₀ D₀ : Type} [DecidableEq V] [Fintype V]
    [DecidableEq E] [DecidableEq E₀] [DecidableEq D] [Fintype D₀]
    {o : Net V E₀ D₀} {T : Finset (Era V E₀)}
    {g : Net V E D} {F H : Finset E} {y : Mask D₀ → ℚ}
    {i j : Mask D₀} {I I' c : Finset (Mask D₀)}
    {U S : Finset V} {x v z : V} {e e₁ e₂ : E} {d : D} {r : Era V E₀}

namespace Frame
variable (a : Frame o T g F y)
def post (a : Frame o T g F y) (I : Finset (Mask D₀)) :=
  (a.possible I).choose

theorem posts (I : Finset (Mask D₀)) :
    a.transfers I (a.post I) := (a.possible I).choose_spec

def cash (I : Finset (Mask D₀)) (i : Mask D₀) (e : E) :=
  if i ∈ a.entries ∧ e ∈ F then a.post I i e else 0

theorem cash_nn (I : Finset (Mask D₀)) (i : Mask D₀) (e : E) :
    0 ≤ a.cash I i e := by
  unfold cash
  split
  · exact (a.posts ..).nn ..
  exact le_rfl

theorem cash_le (I : Finset (Mask D₀)) (i : Mask D₀) (e : E) :
    a.cash I i e ≤ a.post I i e := by
  unfold cash
  split
  · exact le_rfl
  exact (a.posts ..).nn ..

theorem cash_full (hi : i ∈ a.entries) (I : Finset (Mask D₀)) :
    ∑ e ∈ F,a.cash I i e = a.source I i := by
  refine (sum_congr rfl (g:=a.post I i) ?_).trans ((a.posts I).full i hi)
  exact fun e he => ite_eq_left ⟨hi,he⟩

theorem cash_limit (hi : i ∈ a.entries) (I : Finset (Mask D₀)) (H : Finset E) :
    R65.Supply.Net.observed (a.cash I) H i ≤ y i := by
  have hv : ∑ e ∈ H,a.cash I i e = ∑ e ∈ H ∩ F,a.cash I i e := by
    refine (sum_subset inter_subset_left ?_).symm
    intro e he hne
    exact ite_eq_right fun h => hne (mem_inter.mpr ⟨he,h.2⟩)
  have h₁ := hi
  exact hv.trans_le ((sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => a.cash_nn ..)).trans
    ((a.cash_full hi I).trans_le (a.source_bounds I h₁).2))

theorem demanded (hv : 0 < a.cash I i e) :
    i ∈ a.entries ∧ e ∈ F ∧ 0 < a.post I i e ∧
    ∃ r ∈ T,∃ U ∈ o.active r.old,word o U=i ∧ a.Pertains I U := by
  unfold cash at hv
  split at hv
  next ht =>
    refine ⟨ht.1,ht.2,hv,?_⟩
    have hs : 0 < a.source I i := by
      rw [← (a.posts I).full i ht.1]
      exact hv.trans_le (single_le_sum (fun j _ => (a.posts I).nn i j) ht.2)
    by_contra! hn
    have he : a.source I i=0 := by
      apply sum_eq_zero
      intro r hr
      apply sum_eq_zero
      intro U hu
      apply mul_eq_zero_of_left
      dsimp only
      split
      next hx => exact ite_eq_right (hn r hr U hu hx)
      exact rfl
    exact hs.ne' he
  exact (lt_irrefl _ hv).elim

theorem endpoint (hv : 0 < a.cash I i e) (z : R65.Supply.Net.Arm) :
    ∃ v, g.edgeEnd e v ∧ g.within (g.endsAt a.packet (i,z)) v
        (rangePrice*y i) := by
  obtain ⟨hi,he,h0,_⟩ := a.demanded hv
  obtain ⟨_,x,v,hx,hv,hc⟩ := a.actual_edge (a.posts I) hi he h0
  have he : ∃ b : R65.Supply.Net.Arm,g.endsAt a.packet (i,b)=x := by
    rcases hx with hx|hx
    · exact ⟨(center,false),hx.symm⟩
    exact ⟨(center,true),hx.symm⟩
  obtain ⟨b,rfl⟩ := he
  exact ⟨v,hv,((a.localFee i hi z b).trans hc).mono
    (by unfold rangePrice; rw [add_mul,add_comm])⟩


theorem returns (hI : I ⊆ a.entries) (hv : 0 < a.cash I i e) (z : Net.Arm) :
    g.connectedTo (a.goods (insert i I))
      (g.important (a.roots ∪ Pouch.collected a.packet I)) (g.endsAt a.packet (i,z)) := by
  obtain ⟨hi,_,_,_,_,U,_,rfl,h₁⟩ := a.demanded hv
  rcases z with ⟨k,q⟩
  let i := word o U
  let d := a.packet i k
  obtain ⟨f,hf,hused⟩ := h₁.used k
  obtain ⟨b,hb,hf'⟩ := mem_biUnion.mp hused
  have hw : d ∈ a.wordsAt (insert i I) :=
    mem_union_right _ (Pouch.enters.mpr ⟨i,mem_inter.mpr ⟨mem_insert_self ..,hi⟩,k,rfl⟩)
  have sub : a.route d ⊆ a.goods (insert i I) := subset_biUnion_of_mem a.route hw
  have sub' : a.route b ⊆ a.goods (insert i I) :=
    (subset_biUnion_of_mem a.route hb).trans (a.grow (subset_insert ..))
  have h₀ : g.walk (a.goods (insert i I)) (g.ask d).1 (g.ask b).1 :=
    g.walk_trans (g.lift_walk ((a.selected hw).touches _ (mem_filter.mp hf).1) sub)
      (g.walk_symm (g.lift_walk ((a.selected hb).touches _ hf') sub'))
  have hroot : a.roots ∪ Pouch.collected a.packet I=a.wordsAt I := by rw [wordsAt,inter_eq_left.mpr hI]
  rw [hroot]
  refine ⟨_,(g.important_ends hb).1,?_⟩
  cases q
  · exact h₀
  exact g.walk_trans (g.walk_symm (g.lift_walk (a.selected hw).walk sub)) h₀

theorem whole_pay (I : Finset (Mask D₀)) :
    (∑ i ∈ a.entries \ I,R65.Supply.Net.observed (a.cash I) (F) i)=
      sumOver o T (a.claimCost I) := by
  unfold R65.Supply.Net.observed
  rw [sum_congr (rfl : a.entries \ I=a.entries \ I) (g:=a.source I)
    (fun i hi => a.cash_full (mem_sdiff.mp hi).1 I),a.sources]
  unfold worth
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro U _
  dsimp only
  split
  · rfl
  next hn =>
    rcases a.or_zero I r U with he|he
    · exact (hn (mem_sdiff.mpr ⟨he.row,he.fresh⟩)).elim
    rw [he]

theorem issue (I : Finset (Mask D₀)) (H : Finset E) :
    (∑ e ∈ F \ H,a.receipt I e) ≤ Cfg.phys*g.bill (a.goods I \ H) := by
  have hs : a.goods I \ H ⊆ F \ H := sdiff_subset_sdiff (a.sub _)
    (Subset.refl _)
  have he : (∑ e ∈ a.goods I \ H,a.receipt I e)=∑ e ∈ F \ H,a.receipt I e :=
    sum_subset hs fun e he hn => a.dormant fun h => hn (mem_sdiff.mpr ⟨h,(mem_sdiff.mp he).2⟩)
  rw [←he,R67.Net.bill,mul_sum]
  exact sum_le_sum fun _ _ => (a.affordable ..).2

theorem settlement (I : Finset (Mask D₀)) (H : Finset E) :
    sumOver o T (a.claimCost I) ≤
    (∑ i ∈ a.entries \ I,R65.Supply.Net.observed (a.cash I) H i)+
     Cfg.phys*g.bill (a.goods I \ H) + Cfg.ε*g.bill (F) := by
  let X := F
  let B := a.entries \ I
  have he : (∑ i ∈ B,R65.Supply.Net.observed (a.cash I) (X \ H) i) ≤
      Cfg.phys*g.bill (a.goods I \ H) + Cfg.ε*g.bill X := by
    unfold R65.Supply.Net.observed
    rw [sum_comm]
    have hh : ∀ e ∈ X \ H,(∑ i ∈ B,a.cash I i e) ≤ a.receipt I e+Cfg.ε*g.cost e :=
      fun e he => (sum_le_sum (fun i _ => a.cash_le I i e)).trans
        (a.bounded_all (a.posts I) sdiff_subset (mem_sdiff.mp he).1)
    apply (sum_le_sum hh).trans
    rw [sum_add_distrib,←mul_sum]
    exact add_le_add (a.issue I H) (mul_le_mul_of_nonneg_left (g.bill_mono sdiff_subset) Cfg.ε_pos.le)
  rw [← a.whole_pay I,add_assoc]
  apply le_trans _ (add_le_add le_rfl he)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hu : X ⊆ H ∪ (X \ H) := by
    intro e he
    rcases em (e ∈ H) with h|h
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
  exact (sum_le_sum_of_subset_of_nonneg hu (fun j _ _ => a.cash_nn I i j)).trans_eq
    (sum_union disjoint_sdiff_self_right)

theorem local_cash {t : ℚ} (I : Finset (Mask D₀))
    (hI : I' ⊆ a.entries) (e : E) (ht : 0 ≤ t)
    (hm : ∀ i ∈ I',y i ≤ t) :
    ∑ i ∈ I',a.cash I i e ≤ min (g.cost e) (rangePrice*t) := by
  by_cases he : e ∈ F
  · refine (sum_le_sum fun i _ => a.cash_le I i e).trans ?_
    have hb₁ := a.bounded_all (a.posts I) hI he
    have hb₂ := a.bounded_small (a.posts I) hI he ht hm
    have h1 : Cfg.phys+Cfg.ε ≤ 1 := by norm_num [Cfg.phys,Cfg.ε]
    refine le_min ?_ (hb₂.trans ((mul_le_of_le_one_left (mul_nonneg wide.le ht) h1).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) ht)))
    linarith only [hb₁,(a.affordable I e).2,mul_le_mul_of_nonneg_right h1 (g.nn e)]
  simp only [cash,he,and_false,ite_false,sum_const_zero]
  exact le_min (g.nn _) (mul_nonneg range_pos.le ht)

omit [DecidableEq D] in
theorem direct (hi : i ∈ a.entries) (l z : R65.Supply.Net.Arm) :
    g.within (g.endsAt a.packet (i,l)) (g.endsAt a.packet (i,z))
      (rangePrice*y i) :=
  (a.localFee i hi _ _).mono (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left wide.le) (a.nn _))


def sheet : Net.Source g a.packet a.roots a.entries y rangePrice (packSize*g.bill F) where
  goods := a.goods
  mass := a.cash
  positive := a.positive
  scaled := mul_le_mul_of_nonneg_left a.fund pack_pos.le
  grows := a.grow
  cost I _ := (g.bill_mono (a.sub I)).trans (le_mul_of_one_le_left (g.bill_nn _) pack_one)
  on _ hi := a.served hi
  direct _ hi := a.direct hi
  nonneg := a.cash_nn
  allowance I _ hi H := a.cash_limit hi I H
  contact _ _ _ _ hm := a.endpoint hm
  returns _ hI _ _ _ hm := a.returns hI hm
  cap I _ hi e _ := a.local_cash I hi e

def bill (u : Mask D₀ → ℚ) (I : Finset (Mask D₀)) :=
    Cfg.phys*g.bill (a.goods I) - sumOver o T (a.claimCost I) - (∑ i ∈ I,u i) +
      2*Cfg.ε*g.bill F

theorem earns (u : Mask D₀ → ℚ) : a.sheet.Earns u (a.bill u) := by
  intro I _ H
  have ht := a.settlement I H
  have he := g.disjoint_bill (disjoint_sdiff_inter (a.goods I) H)
  rw [sdiff_union_inter] at he
  have hx := congrArg (fun q : ℚ => Cfg.phys*q) he
  have hw := congrArg (fun q : ℚ => q*g.bill F) prec_eq
  have hn := mul_nonneg Cfg.ε_pos.le (g.bill_nn F)
  simp only [sheet,bill]
  linarith only [ht,hx,hw,hn]

end Frame
end
end R65.Supply.Transport