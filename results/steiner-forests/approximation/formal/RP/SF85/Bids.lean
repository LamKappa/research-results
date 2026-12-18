import RP.SF85.Automatic
/-! §6.4. Physical columns with explicit finite mask lists. A later block
may detect earlier words, provided *earlier* masks vanish on later words. -/
namespace R85
open Finset Module Submodule
noncomputable section
open scoped Classical

structure Bid (E D : Type) where
  buy : Finset E
  masks : Finset (Mask D)
  claim : Finset (Mask D)

namespace Bid
variable {V E D : Type} [Fintype D] [DecidableEq E]
  {g : Net V E D} {P : Finset E} {x y : Bid E D}

def eval (x : Bid E D) := Net.evalRows (fun i : ↥x.masks => i.val)
def seen (x : Bid E D) (σ : Mask D) : Prop := ∃ b ∈ x.masks, pair σ b ≠ 0
instance seenDec (x : Bid E D) (σ : Mask D) : Decidable (x.seen σ) := by
  unfold seen;infer_instance

def certified (g : Net V E D) (P : Finset E) (x : Bid E D) : Prop :=
  (∀ b ∈ x.masks, g.realizes P x.buy b) ∧ faithful x.eval (rows id x.claim)

def together (x y : Bid E D) : Bid E D :=
  ⟨x.buy ∪ y.buy,x.masks ∪ y.masks,x.claim ∪ y.claim⟩

def narrow (x : Bid E D) (L : Finset (Mask D)) : Bid E D :=
  ⟨x.buy,x.masks,L⟩

omit [DecidableEq E] in
theorem eval_zero {σ : Mask D} : x.eval σ = 0 ↔ ¬ x.seen σ := by
  constructor
  · intro he
    rintro ⟨b,hb,hn⟩
    exact hn (congrFun he ⟨b,hb⟩)
  · intro h
    funext i
    by_contra hn
    exact h ⟨i.val,i.property,hn⟩

omit [DecidableEq E] in
theorem reduce (h : certified g P x) {L : Finset (Mask D)} (hl : L ⊆ x.claim) :
    certified g P (x.narrow L) :=
  ⟨h.1,h.2.sub (rows_mono _ hl)⟩

omit [DecidableEq E] in
theorem noticed (h : certified g P x) {σ : Mask D} (hh : σ ∈ x.claim) (hne : σ ≠ 0) :
    x.seen σ := by
  by_contra hn
  exact hne (h.2 σ (row_mem id hh) (eval_zero.mpr hn))

omit [DecidableEq E] in
theorem seen_cost {Z : R → Stamp V} {A : Finset R} (book : g.Funded P Z A)
    (h : certified g P x) (words : Finset (Mask D)) (hw : ∀ σ ∈ words, x.seen σ) :
    (∑ j ∈ words, g.exposure Z A j) ≤ g.bill x.buy := by
  change (∑ j ∈ words, ∑ i ∈ fiber A (g.word Z) j, Net.duration Z i) ≤ _
  rw [sum_counted]
  apply g.funded_assign book (filter_subset _ _)
  intro i hi
  obtain ⟨ha,hj⟩ := mem_filter.mp hi
  obtain ⟨b,hb,hnb⟩ := hw _ hj
  exact g.witness_cross (fun hl => hnb (g.mask_orthogonal (h.1 _ hb) (book.old _ ha) hl))

omit [DecidableEq E] in
theorem no_mix {σ : Mask D} (h : ∀ i ∈ y.claim, ¬x.seen i)
    (hs : σ ∈ rows id y.claim) : x.eval σ = 0 := by
  have hle : rows id y.claim ≤ x.eval.ker :=
    rows_le.mpr (fun i hi => eval_zero.mpr (h _ hi))
  exact hle hs

theorem joint (hx : certified g P x) (hy : certified g P y)
    (h : ∀ i ∈ y.claim, ¬x.seen i) : certified g P (x.together y) := by
  constructor
  · intro b hb
    rcases mem_union.mp hb with h1|h2
    · exact g.join_mono (hx.1 _ h1) subset_union_left
    · exact g.join_mono (hy.1 _ h2) subset_union_right
  · intro z hz he
    change z ∈ rows id (x.claim ∪ y.claim) at hz
    rw [rows_union] at hz
    have he' := eval_zero.mp he
    have hz1 : x.eval z = 0 := eval_zero.mpr (by
      rintro ⟨b,hb,hn⟩
      exact he' ⟨b,mem_union_left _ hb,hn⟩)
    have hz2 : y.eval z = 0 := eval_zero.mpr (by
      rintro ⟨b,hb,hn⟩
      exact he' ⟨b,mem_union_right _ hb,hn⟩)
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add,no_mix h hv,add_zero] at hz1
    rw [hx.2 _ hu hz1,zero_add] at hz2 ⊢
    exact hy.2 _ hv hz2

theorem actual_refund [Fintype V] [DecidableEq V] {F : Finset E} {hist : History E}
    (hx : certified g P x) (hf : g.Minimal P F) (hh : g.Progress P g.cost hist) :
    ∃ H ⊆ F \ (P ∪ x.buy), g.completes (P ∪ x.buy) H ∧
      g.bill H + ∑ j ∈ x.claim, g.credit P F hist j ≤ g.bill F :=
  (g.refunds P F hist hf hh).2 _ (fun i : ↥x.masks => i.val) _
    (fun i => hx.1 _ i.property) hx.2

end Bid
end
end R85
