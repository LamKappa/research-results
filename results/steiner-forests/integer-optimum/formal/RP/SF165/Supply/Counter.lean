import RP.SF165.Supply.Budget

/-! Retracing an actually used original crossing to its root or a
selected printed name. Auxiliary edges are never credited as real
material. -/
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

def onlyFirst := ∀ i ∈ a.entries,∀ k,b.packet i k=b.packet i center

theorem first_name (h₀ : full=false) (h₁ : a.onlyFirst)
    (p : a.State) (hi : i ∈ a.entries) (k : Width) :
    a.names p i k=b.packet i center := by
  have hx : a.alt i=false := Bool.eq_false_iff.mpr fun ht =>
    (Bool.eq_false_iff.mp h₀ (a.flexibleAt _ hi ht).1)
  rw [a.retained p hx,h₁ _ hi k]

theorem absent (p : a.State) (I : Finset (Mask D)) (hp : g.closed P (tag U))
    (he : e ∈ g.crossingSet a.carrier (tag U)) :
    e ∈ a.realUse p I ↔ Sum.inl e ∈ (a.frame p).goods I := by
  have hn : e ∉ P := fun h => (mem_filter.mp he).2 (sub_eq_zero.mpr (hp _ h))
  simp [realUse,ship,hn]

theorem at_entrance (p : a.State) (hs : I ⊆ a.entries)
    (hc : a.clear U) (ha : silentOn H (word g U))
    (hp : g.closed P (tag U)) (hu : g.width a.carrier (tag U)=1)
    (he : e ∈ g.crossingSet a.carrier (tag U)) (hm : e ∈ a.realUse p I) :
    ∃ j ∈ I,∃ k,word g U (a.names p j k)≠0 := by
  let G := graph g P H
  have hx : Sum.inl e ∈ G.crossingSet (material P a.carrier H) (tag U) := by
    rw [crossings hp ha]
    exact paid_mem.mpr he
  obtain ⟨t,ht,hw⟩ := mem_biUnion.mp ((a.absent p I hp he).mp hm)
  have hy := (width hp ha a.carrier).trans hu
  have hz : G.sig (tag U) t ≠ 0 := ((a.frame p).selected ht).single
      (fun _ h => card_le_one.mp hy.le _ h _ hx) |>.mpr ⟨hx,hw⟩
  rcases a.either_task p hs ht with hroot|⟨j,hj,k,rfl⟩
  · exact (hz ((a.frame p).unmarked (Subset.refl _) hc hroot)).elim
  exact ⟨j,hj,k,hz⟩

theorem idle_one (p : a.State) (I : Finset (Mask D))
    (he : e ∈ g.crossingSet a.carrier (tag U)) (hn : e ∉ a.realUse p I) :
    1 ≤ a.idle p I U :=
  card_pos.mpr ⟨_,mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1,hn⟩,(mem_filter.mp he).2⟩⟩

theorem untouched (p : a.State) (hs : I ⊆ a.entries)
    (hc : a.clear o.2) (ha : silentOn H (letter g o)) (ho : o ∈ book g T)
    (hu : weight g a.carrier o=1)
    (hq : ∀ i ∈ a.entries,∀ k,letter g o (b.packet i k)=0) :
    1 ≤ a.cashAt p I o := by
  obtain ⟨e,he⟩ := card_pos.mp (by exact Nat.zero_lt_one.trans_eq hu.symm :
    0<weight g a.carrier o)
  have hn : e ∉ a.realUse p I := by
    intro hm
    have hp := frozen a.clock (at_book.mp ho).1 (at_book.mp ho).2
    obtain ⟨j,hj,k,h⟩ := a.at_entrance p hs hc ha hp hu he hm
    obtain ⟨i,hi,t,he'⟩ := Pouch.enters.mp
      (a.original_union p hs (Pouch.enters.mpr ⟨j,hj,k,rfl⟩))
    exact h (he' ▸ hq i hi t)
  exact (Nat.one_le_cast.mpr (a.idle_one p I he hn)).trans (a.alone p I o)

theorem reimbursed (p : a.State) (hs : I ⊆ a.entries)
    (h₀ : full=false) (h₁ : a.onlyFirst)
    (hc : a.clear o.2) (ha : silentOn H (letter g o)) (ho : o ∈ book g T)
    (hu : weight g a.carrier o=1) (hn : letter g o ∉ I) :
    1 ≤ a.cashAt p I o := by
  obtain ⟨e,he⟩ := card_pos.mp (Nat.zero_lt_one.trans_eq hu.symm)
  by_cases hm : e ∈ a.realUse p I
  · have hp := frozen a.clock (at_book.mp ho).1 (at_book.mp ho).2
    obtain ⟨j,hj,k,h⟩ := a.at_entrance p hs hc ha hp hu he hm
    rw [a.first_name h₀ h₁ p (hs hj) k] at h
    have hne : j≠letter g o := fun he => hn (he ▸ hj)
    apply le_add_of_nonneg_of_le (a.proceeds_nn ..)
    apply le_trans _ (single_le_sum (f:=fun i => coupon b full i (letter g o))
      (fun _ _ => coupon_nn ..) hj)
    rw [coupon,ite_eq_right (Bool.eq_false_iff.mp h₀),ite_eq_left ⟨hne,h⟩]
  exact (Nat.one_le_cast.mpr (a.idle_one p I he hm)).trans (a.alone p I o)

theorem entirely_idle (p : a.State) (hs : I ⊆ a.entries)
    (hc : a.clear U) (ha : silentOn H (word g U)) (hp : g.closed P (tag U))
    (hu : g.width a.carrier (tag U) ≤ 2)
    (hq : ∀ j ∈ I,∀ k,word g U (a.names p j k)=0)
    (hn : 0 < a.idle p I U) : a.idle p I U=g.width a.carrier (tag U) := by
  let G := graph g P H
  obtain ⟨e,he⟩ := card_pos.mp hn
  obtain ⟨hek,hej⟩ := mem_filter.mp he
  obtain ⟨hem,he'⟩ := mem_sdiff.mp hek
  have he₀ : e ∈ g.crossingSet a.carrier (tag U) := mem_filter.mpr ⟨hem,hej⟩
  have he₁ : Sum.inl e ∈ G.crossingSet (material P a.carrier H) (tag U) := by
    rw [crossings hp ha];exact paid_mem.mpr he₀
  apply le_antisymm (R67.Net.width_mono sdiff_subset _)
  apply card_le_card
  intro f hf
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hf).1,?_⟩,(mem_filter.mp hf).2⟩
  intro hm
  obtain ⟨t,ht,hw⟩ := mem_biUnion.mp ((a.absent p I hp hf).mp hm)
  have hf₁ : Sum.inl f ∈ G.crossingSet (material P a.carrier H) (tag U) := by
    rw [crossings hp ha];exact paid_mem.mpr hf
  have hz : G.sig (tag U) t=0 := by
    rcases a.either_task p hs ht with hr|⟨j,hj,k,rfl⟩
    · exact (a.frame p).unmarked (Subset.refl _) hc hr
    exact hq _ hj k
  have hd : Sum.inl f ≠ (Sum.inl e : Material E D) :=
    fun h => he' ((Sum.inl.inj h) ▸ hm)
  have hx := ((a.frame p).selected ht).even_other
    ((width hp ha _).trans_le hu) hz hf₁ he₁ hd hw
  exact he' ((a.absent p I hp he₀).mpr (mem_biUnion.mpr ⟨t,ht,hx⟩))

end Batch
end
end R65.Supply.Pins
