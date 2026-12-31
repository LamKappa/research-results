import RP.SF167.Designated
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

namespace Season.Scene
open Parcel Docket Sweep
variable [tune : Precision]
    {a : Scene g P F h Y T} {cfg : Setup} {Q : Partition V} {X : Finset (Mask D)}

variable {v : Mask D → ℚ} {e f : E} {b : Occ V E} {z₀ : ℚ}
def receiptValue (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (s : E → Mask D) (v : Mask D → ℚ) (b : Occ V E) :=
  R67.r * ∑ i ∈ g.labels P h, if receiver g P F h T s b i then
    portion g P F h T s b * v i else 0

omit tune in
theorem receipt_nn (hv : ∀ i ∈ g.labels P h,0 ≤ v i) (s : E → Mask D)
    (b : Occ V E) : 0 ≤ receiptValue g P F h T s v b := by
  apply mul_nonneg r_pos.le
  exact sum_nonneg fun i hi => by
    split
    · exact mul_nonneg (at_tilt _ _ _ _ _ _ _).1.le (hv _ hi)
    exact le_rfl

omit tune in
theorem receipt_single (hv : ∀ i ∈ g.labels P h,0 ≤ v i)
    (hi : i ∈ g.labels P h) (he : receiver g P F h T s b i) :
    R67.r * (portion g P F h T s b * v i) ≤ receiptValue g P F h T s v b := by
  unfold receiptValue
  apply mul_le_mul_of_nonneg_left _ r_pos.le
  have hx : portion g P F h T s b*v i =
      if receiver g P F h T s b i then portion g P F h T s b*v i else 0 := (ite_eq_left he).symm
  refine hx.trans_le ?_
  apply single_le_sum _ hi
  intro j hj
  split
  · exact mul_nonneg (at_tilt _ _ _ _ _ _ _).1.le (hv _ hj)
  exact le_rfl

theorem earns (ht : a.markedTree J) (_hb : b ∈ book g T)
    (hw : g.width F (Net.tag b.2)=2) (hh : word g b.2=finalMask g P F T J)
    (he : e ∈ g.crossingSet F (Net.tag b.2)) (hp : sponsor g P F h T J v (a.paths e))
    (hv : ∀ i ∈ g.labels P h,0 ≤ v i) :
    R67.r * Price.floorV ≤ receiptValue g P F h T a.paths v b := by
  have hj := qualified a.clock ht.1
  have hr : receiver g P F h T a.paths b (a.paths e) :=
    ⟨⟨_,he,rfl⟩,J,ht.1,.inr ⟨hw,hh,ht.2.1,hp.1,hp.2.1⟩⟩
  have hu : b ∉ allMixed g P F T := by
    intro hx
    have hc := count_owners a.clock a.minimal hx
    rw [hh,last_private hj.1,card_singleton,hw] at hc
    contradiction
  have ht := receipt_single hv (pair_posted a.clock hp.1) hr
  rw [portion,ite_eq_right hu,one_mul] at ht
  exact (mul_le_mul_of_nonneg_left hp.2.2 r_pos.le).trans ht

theorem rebate_or_delete (R : Roots a v) (ht : a.markedTree J)
    (hb : b ∈ book g T) (hw : g.width F (Net.tag b.2)=2)
    (hh : word g b.2=finalMask g P F T J) (hv : ∀ i ∈ g.labels P h,0 ≤ v i) :
    g.width (R.bid J).buy (Net.tag b.2) ≤ 1 ∨
      R67.r*Price.floorV ≤ receiptValue g P F h T a.paths v b := by
  by_cases ht' : g.width (R.bid J).buy (Net.tag b.2) ≤ 1
  · exact Or.inl ht'
  right
  have ha := R.special J ht
  have hsub : (R.bid J).buy ⊆ F := ha.sub.trans (support_sub ..)
  let G := g.crossingSet (R.bid J).buy (Net.tag b.2)
  have he : G = g.crossingSet F (Net.tag b.2) :=
    eq_of_subset_of_card_le (filter_subset_filter _ hsub) (hw.le.trans (lt_of_not_ge ht'))
  obtain ⟨e,f,hn,he'⟩ := card_eq_two.mp (show G.card=2 by rw [he];exact hw)
  have h₁ : e ∈ G := he'.symm ▸ mem_insert_self ..
  have h₂ : f ∈ G := he'.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hee : e ∈ g.crossingSet F (Net.tag b.2) := he ▸ h₁
  have hff : f ∈ g.crossingSet F (Net.tag b.2) := he ▸ h₂
  obtain ⟨hr,hu⟩ := at_book.mp hb
  have hsum : a.paths e+a.paths f=finalMask g P F T J := by
    rw [←hh]
    exact funext fun d => (Docket.pair_eq a.routing (frozen a.clock hr hu) hw hee hff hn d).symm
  have hde := ha.paired e (mem_filter.mp hee).1 f (mem_filter.mp hff).1 hsum
    (mem_filter.mp h₁).1 (mem_filter.mp h₂).1
  obtain ⟨_,_,_,_,hp|hp⟩ := mem_filter.mp hde
  · exact earns ht hb hw hh hee hp hv
  have eq : finalMask g P F T J-a.paths e=a.paths f := by rw [←hsum,add_comm,add_sub_cancel_right]
  exact earns ht hb hw hh hff (eq ▸ hp) hv

end Season.Scene
end
end R67.Era
