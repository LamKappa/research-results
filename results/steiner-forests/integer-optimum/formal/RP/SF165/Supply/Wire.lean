import RP.SF165.Supply.Skeleton
import RP.SF165.Supply.Scores

/-! A true single used crossing needs a used temporary name of the
same signature. Two used crossings leave the activated name outside
the pruned forest at a regular occurrence. -/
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

open R67.Era (word)
variable {u : E} {w : Material E D → ℕ}

namespace Skeleton
variable (a : Skeleton g P W H R B w)

def idle (A : Finset E) (U : Finset V) := g.width (A \ a.chosen) (tag U)

theorem alive (he : u ∈ a.chosen) : Sum.inl u ∈ a.test :=
  mem_toLeft.mp (mem_sdiff.mp he).1

theorem balance (hs : W ⊆ A) (U : Finset V) :
    a.idle A U + g.width a.chosen (tag U) = g.width A (tag U) := by
  have h₀ : g.crossingSet a.chosen (tag U) ⊆ g.crossingSet A (tag U) :=
    filter_subset_filter _ (a.chosen_sub.trans hs)
  have he : g.crossingSet (A \ a.chosen) (tag U) =
      g.crossingSet A (tag U) \ g.crossingSet a.chosen (tag U) := by
    ext e
    simp only [R67.Net.crossingSet,mem_filter,mem_sdiff]
    tauto
  rw [idle,R67.Net.width,he,card_sdiff_of_subset h₀]
  exact Nat.sub_add_cancel (card_le_card h₀)

theorem complete (h : a.idle A U=0) (he : u ∈ g.crossingSet A (tag U)) :
    u ∈ a.chosen := by
  by_contra hn
  have hx : 0<a.idle A U := card_pos.mpr
    ⟨_,mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp he).1,hn⟩,(mem_filter.mp he).2⟩⟩
  exact hx.ne h.symm

theorem triggered (hu : a.quiet U) (hp : g.closed P (tag U))
    (hw : g.width a.chosen (tag U)=1) :
    ∃ d ∈ H,Sum.inr d ∈ a.test ∧ word g U d≠0 := by
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_lt_one.trans_eq hw.symm)
  obtain ⟨f,hf,ht,hne⟩ := a.audit.no_single (a.avoiding hu).silent
    (a.alive (mem_filter.mp hj).1) (mem_filter.mp hj).2
  rcases f with v|d
  · have hn : v ∉ P := fun h => ht (sub_eq_zero.mpr (hp v h))
    have hc : v ∈ a.chosen := mem_sdiff.mpr ⟨mem_toLeft.mpr hf,hn⟩
    exact (hne (congrArg Sum.inl (card_le_one.mp hw.le _ (mem_filter.mpr ⟨hc,ht⟩) _ hj))).elim
  have hd := inr_mem_disjSum.mp (a.tested hf)
  refine ⟨d,hd,hf,?_⟩
  simpa only [graph,R67.Net.jump,Sum.elim_inr,ite_eq_left hd,word,R67.Net.sig] using ht

theorem virtual_edge (hu : a.quiet U) (ha : Own g P H U d) (hw : g.width a.chosen (tag U)=1) :
    Sum.inr d ∈ a.test := by
  obtain ⟨t,ht,hx,hi⟩ := a.triggered hu ha.base hw
  exact ha.only t ht hi ▸ hx

theorem dual (hu : a.quiet U) (ha : Own g P H U d) (hs : W ⊆ A)
    (hb : g.width A (tag U)=2) (hm : a.idle A U=0) :
    Sum.inr d ∉ a.lines := by
  intro hx
  let G := graph g P H
  have h₁ : G.crossingSet a.lines (tag U)=
      insert (Sum.inr d) (add D (g.crossingSet A (tag U))) := by
    ext e
    constructor
    · intro he
      obtain ⟨he,hj⟩ := mem_filter.mp he
      rcases ha.exclusive (a.ordered.sub (a.stem.sub he)) hj with h|⟨i,hi,rfl,h⟩
      · exact mem_insert.mpr (.inl h)
      exact mem_insert_of_mem (Pins.paid_mem.mpr (mem_filter.mpr ⟨hs hi,h⟩))
    intro he
    rcases mem_insert.mp he with rfl|h
    · exact mem_filter.mpr ⟨hx,ha.edge⟩
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    have he := a.alive (a.complete hm hi)
    have hj : G.jump (tag U) (Sum.inl i)≠0 := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨a.true_wire hu he hj,hj⟩
  have he := a.stem.even hu
  change (G.crossingSet a.lines (tag U)).card % 2=0 at he
  change (g.crossingSet A (tag U)).card=2 at hb
  rw [h₁,card_insert_of_notMem Pins.aux_not_paid,add,card_map,hb] at he
  contradiction

theorem all_or_none (hu : a.quiet U) (ha : Own g P H U d) (hs : W ⊆ A)
    (hb : g.width A (tag U)=2) (hn : Sum.inr d ∉ a.test) :
    a.idle A U=0 ∨ a.idle A U=2 := by
  have hx := a.balance hs U
  have h₁ : g.width a.chosen (tag U)≠1 := fun h => hn (a.virtual_edge hu ha h)
  omega

theorem one_left (hu : a.quiet U) (ha : Own g P H U d) (hs : W ⊆ A)
    (hb : g.width A (tag U)=2) (hy : Sum.inr d ∈ a.test) :
    0 < a.idle A U := by
  exact Nat.pos_of_ne_zero fun hn => a.dual hu ha hs hb hn (a.true_wire hu hy ha.edge)

end Skeleton
end
end R65.Supply.Activation
