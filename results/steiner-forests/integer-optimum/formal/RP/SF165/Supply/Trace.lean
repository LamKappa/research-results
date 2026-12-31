import RP.SF165.Supply.JointOffers
import RP.SF167.TrueQuote

/-! The pricing graph may have auxiliary zero-cost edges. Its requests need
only a path in the comparison material. A path certificate records the exact
binary cut identity and the real continuity needed to return to old anchors. -/
namespace R65.Supply.Transport
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize prec
open R67.Era (word)
open R67.Net (tag)
open scoped Classical

variable {V E D : Type} [DecidableEq E] {g : Net V E D}
    {F P A H : Finset E} {d : D} {e e' : E} {l : V → Bit}

structure Trace (g : Net V E D) (F : Finset E) (d : D) (H : Finset E) : Prop where
  sub : H ⊆ F
  walk : g.walk H (g.ask d).1 (g.ask d).2
  parity : ∀ l,g.sig l d = ∑ e ∈ H,g.jump l e
  touches : ∀ e ∈ H, g.walk H (g.ask d).1 (g.ends e).1

namespace Trace
theorem built (hf : g.forest P) (hp : P ⊆ F)
    (hw : g.walk P (g.ask d).1 (g.ask d).2) :
    Trace g F d (g.path P (g.ask d).1 (g.ask d).2) := by
  have hw' := g.path_walk hf hw
  refine ⟨(g.path_sub _ _ _).trans hp,hw',g.path_formula hf hw,?_⟩
  intro e he
  have h₁ := g.sub_path_eq hf hw' (g.path_sub ..)
  exact g.walk_symm (g.path_origin hw' (h₁.symm ▸ he)).2

theorem exists_of (hp : P ⊆ F) (hw : g.walk P (g.ask d).1 (g.ask d).2) :
    ∃ H ⊆ P,Trace g F d H := by
  obtain ⟨Q,hq,hf,h⟩ := g.forestify P
  exact ⟨_,(g.path_sub _ _ _).trans hq,built hf (hq.trans hp) (h _ _ hw)⟩

theorem cross (hs : Trace g F d H) (hd : g.sig l d ≠ 0) :
    ∃ e ∈ g.crossingSet F l, e ∈ H := by
  by_contra! hh
  exact hd (sub_eq_zero.mpr (g.walk_const hs.walk (fun e he => by
    apply sub_eq_zero.mp
    by_contra hn
    exact hh _ (mem_filter.mpr ⟨hs.sub he,hn⟩) he)))

theorem single (hs : Trace g F d H)
    (he : ∀ f ∈ g.crossingSet F l,f=e) :
    g.sig l d ≠ 0 ↔ e ∈ g.crossingSet F l ∧ e ∈ H := by
  constructor
  · intro hd
    obtain ⟨f,hf,h⟩ := hs.cross hd
    rw [←he f hf]
    exact ⟨hf,h⟩
  rintro ⟨hk,h⟩
  rw [hs.parity,sum_eq_single_of_mem e h]
  · exact (mem_filter.mp hk).2
  intro i hi hne
  by_contra hn
  exact hne (he _ (mem_filter.mpr ⟨hs.sub hi,hn⟩))

theorem narrow (hs : Trace g F d H) (hw : g.width F l ≤ 2) (hd : g.sig l d ≠ 0) :
    g.width H l=1 := by
  obtain ⟨e,he,hm⟩ := hs.cross hd
  have hu : e ∈ g.crossingSet H l := mem_filter.mpr ⟨hm,(mem_filter.mp he).2⟩
  apply le_antisymm _ (card_pos.mpr ⟨e,hu⟩)
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hne
  have hsub : {i,j} ⊆ g.crossingSet F l :=
    (insert_subset hi (singleton_subset_iff.mpr hj)).trans (filter_subset_filter _ hs.sub)
  have heq := eq_of_subset_of_card_le hsub (hw.trans_eq (card_pair hne).symm)
  have h₀ : ({i,j} : Finset E) ⊆ H :=
    insert_subset (mem_filter.mp hi).1 (singleton_subset_iff.mpr (mem_filter.mp hj).1)
  apply hd
  rw [hs.parity,←sum_subset h₀]
  · rw [sum_pair hne,(bit_cases _).resolve_left (mem_filter.mp hi).2,
      (bit_cases _).resolve_left (mem_filter.mp hj).2]
    decide
  intro k hk hnot
  by_contra hh
  exact hnot (heq.symm ▸ (show k ∈ g.crossingSet F l from mem_filter.mpr ⟨hs.sub hk,hh⟩))

theorem even_other (hs : Trace g F d H) (hw : g.width F l ≤ 2) (hd : g.sig l d=0)
    (he : e ∈ g.crossingSet F l) (he' : e' ∈ g.crossingSet F l) (hne : e ≠ e')
    (h : e ∈ H) : e' ∈ H := by
  by_contra hn
  rw [hs.parity,sum_eq_single_of_mem e h] at hd
  · exact (mem_filter.mp he).2 hd
  intro i hi hno
  by_contra hx
  have heq := eq_of_subset_of_card_le
    (show {e,e'} ⊆ g.crossingSet F l from insert_subset he (singleton_subset_iff.mpr he'))
    (hw.trans_eq (card_pair hne).symm)
  have h0 : i ∈ ({e,e'} : Finset E) := heq.symm ▸
    (show i ∈ g.crossingSet F l from mem_filter.mpr ⟨hs.sub hi,hx⟩)
  exact hn ((mem_singleton.mp ((mem_insert.mp h0).resolve_left hno)) ▸ hi)

theorem odd_other (hs : Trace g F d H) (hw : g.width F l ≤ 2) (hd : g.sig l d ≠ 0)
    (he : e ∈ g.crossingSet F l) (he' : e' ∈ g.crossingSet F l) (hne : e ≠ e')
    (h : e ∈ H) : e' ∉ H := by
  intro he''
  exact hne (card_le_one.mp (hs.narrow hw hd).le _
    (mem_filter.mpr ⟨h,(mem_filter.mp he).2⟩) _ (mem_filter.mpr ⟨he'',(mem_filter.mp he').2⟩))

end Trace

variable [DecidableEq V] {U S : Finset V} {x y : V}
def side (g : Net V E D) (d : D) (x : V) :=
  x=(g.ask d).1 ∨ x=(g.ask d).2

omit [DecidableEq E] in
theorem inside (hd : word g U d≠0) :
    ∃ x ∈ U,side g d x := by
  by_cases h1 : (g.ask d).1 ∈ U
  · exact ⟨_,h1,.inl rfl⟩
  by_cases h2 : (g.ask d).2 ∈ U
  · exact ⟨_,h2,.inr rfl⟩
  exact (hd (by simp [word,R67.Net.sig,tag,h1,h2])).elim

omit [DecidableEq E] in
theorem stays (hd : word g U d≠0) (hx : side g d x) (hS : S ⊆ U) (hx' : x ∈ S) :
    word g S d≠0 := by
  intro he
  have h₁ := R67.Net.tagged.mp (sub_eq_zero.mp he)
  apply hd
  apply sub_eq_zero.mpr
  apply R67.Net.tagged.mpr
  rcases hx with rfl|rfl
  · exact iff_of_true (hS hx') (hS (h₁.mp hx'))
  exact iff_of_true (hS (h₁.mpr hx')) (hS hx')

end
end R65.Supply.Transport
