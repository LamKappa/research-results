import RP.SF165.Stop.Coverage
import RP.SF165.Stop.Context

/-! Sequential insertion in the very same prior context. Aggregate
supports are physical unions. Every claimed discount still has an actual
authorization path at the end. -/

namespace R65.Stop.NetCost
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v : V} {p q : V → ℚ} {a b t : ℚ}

variable {m : Shop V}

def Service (m : Shop V) (g : Net V E D) (N : Finset E) (M : Finset V)
    (q : V → ℚ) (S : Finset V) (a : ℚ) :=
  ∀ H X, M ⊆ X → ∃ R ⊆ N, licensed m g (H ∪ R) S q ∧
      g.bill R + mixed g (H ∪ R) (X ∪ S) m.prize q m.weight ≤
        a + mixed g H X m.prize q m.weight

theorem Service.weaken (h : Service m g N M q S a) (he : a ≤ b) :
    Service m g N M q S b := by
  intro H X hm
  obtain ⟨R,hr,hg,hc⟩ := h H X hm
  exact ⟨R,hr,hg,hc.trans (add_le_add he le_rfl)⟩

theorem Service.merge (h : Service m g N M q S a) (h' : Service m g N M q B b) :
    Service m g N M q (S ∪ B) (a+b) := by
  intro H X hm
  obtain ⟨R,hr,hg,hc⟩ := h H X hm
  obtain ⟨T,ht,hl,hd⟩ := h' (H ∪ R) (X ∪ S) (hm.trans subset_union_left)
  refine ⟨R ∪ T,union_subset hr ht,?_,?_⟩
  · rw [← union_assoc]
    intro v hv
    rcases mem_union.mp hv with hs|hb
    · exact (hg.more subset_union_left) _ hs
    exact hl _ hb
  rw [← union_assoc,← union_assoc]
  linarith only [g.union_le R T,hc,hd]

theorem empty_service (m : Shop V) (g : Net V E D) (N : Finset E) (M : Finset V) (q : V → ℚ) :
    Service m g N M q ∅ 0 := by
  intro H X _
  exact ⟨∅,empty_subset _,by simp [licensed],by simp⟩

theorem Service.sum {J : Type} (W : Finset J) (f : J → Finset V) (p : J → ℚ)
    (h : ∀ j ∈ W, Service m g N M q (f j) (p j)) :
    Service m g N M q (W.biUnion f) (∑ j ∈ W, p j) := by
  induction W using Finset.induction_on with
  | empty => simpa using empty_service m g N M q
  | @insert j W hj ih =>
    rw [biUnion_insert,sum_insert hj]
    exact (h _ (mem_insert_self ..)).merge (ih fun _ he => h _ (mem_insert_of_mem he))

theorem Allows.service (h : Allows g N m.prize M S a) :
    Service m g N M m.prize S a := by
  intro H X hm
  obtain ⟨R,hr,hc⟩ := h H X hm
  refine ⟨R,hr,ordinary_license m g _ _,?_⟩
  rw [ordinary_mixed,ordinary_mixed]
  exact hc

theorem no_discount (hp : ∀ v, 0 ≤ m.prize v) (hq : ∀ v, 0 ≤ q v)
    (he : ∀ v ∈ S, q v = m.prize v) (hm : 0 ≤ m.weight) (ht : m.weight ≤ 1) :
    Service m g N M q S (∑ v ∈ S \ M, m.prize v) := by
  intro H X hh
  refine ⟨∅,empty_subset _,fun _ hv h => (h.ne (he _ hv)).elim,?_⟩
  have hsub : S \ X ⊆ S \ M := sdiff_subset_sdiff (Subset.refl _) hh
  have hl : (∑ v ∈ S \ X, q v) = ∑ v ∈ S \ X, m.prize v :=
    sum_congr rfl fun _ hv => he _ (mem_sdiff.mp hv).1
  have hu := add_names hp g H X S
  have hv := add_names hq g H X S
  rw [hl] at hv
  have hw := sum_le_sum_of_subset_of_nonneg (f:=m.prize) hsub (fun _ _ _ => hp _)
  rw [g.bill_empty,zero_add,union_empty,mixed,mixed]
  linarith only [hw,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ht),
    mul_le_mul_of_nonneg_left hv hm]

end
end R65.Stop.NetCost
