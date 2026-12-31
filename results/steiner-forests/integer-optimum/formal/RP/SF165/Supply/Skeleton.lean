import RP.SF165.Supply.Correction
import RP.SF165.Supply.Integrate
import RP.SF165.Supply.Paths

/-! The minimal mixed test survives on the pruned forest and on at
most rank many additional edges. The projected support has no unnamed
auxiliary material. -/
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

def gates (g : Net V E D) (P : Finset E) (H R : Finset D) (C : Finset (Material E D)) :=
  g.important R ∪ (graph g P H).vertices C

theorem trim (ht : Stem (graph g P H) T K₀ (gates g P H R C))
    (hc : checks g P H R B (T ∪ C)) :
    checks g P H R B (K₀ ∪ C) := by
  rintro z ⟨hz,l,hr,hk⟩
  obtain ⟨m,hm,ha⟩ := ht.agree (coordinate z) (hk.sub subset_union_left)
  apply hc _ ⟨hz,m,?_,?_⟩
  · intro d hd
    have hp := g.important_ends hd
    rw [hr _ hd,R67.Net.sig,R67.Net.sig,ha _ (mem_union_left _ hp.1),ha _ (mem_union_left _ hp.2)]
  intro e he
  rcases mem_union.mp he with h|h
  · exact hm _ h
  have hv := (graph g P H).vertices_pair h
  rw [R67.Net.jump,ha _ (mem_union_right _ hv.1),ha _ (mem_union_right _ hv.2)]
  exact hk _ (mem_union_right _ h)

structure Skeleton (g : Net V E D) (P W : Finset E) (H R : Finset D)
    (B : Finset (Mask D)) (w : Material E D → ℕ) where
  forest : Finset (Material E D)
  ordered : Ordered (graph g P H) (material P W H) w forest
  more : Finset (Material E D)
  sub : more ⊆ material P W H
  rank : more.card ≤ R.card
  lines : Finset (Material E D)
  stem : Stem (graph g P H) forest lines (gates g P H R more)
  test : Finset (Material E D)
  keep : test ⊆ lines ∪ more
  audit : Kernel g P H R B test

theorem sparse (hu : Identifies g P L R B) (hw : L ⊆ W) (H : Finset D)
    (w : Material E D → ℕ) :
    Nonempty (Skeleton g P W H R B w) := by
  obtain ⟨T,hT⟩ := ordered (graph g P H) (material P W H) w
  obtain ⟨C,hC,hn,hK⟩ := corrections hT (checks.whole hu hw H)
  obtain ⟨Q,hQ⟩ := prune _ hT.forest (gates g P H R C)
  obtain ⟨K,hsub,hk⟩ := minimal (trim hQ hK)
  have hr := R67.Parcel.coord_size hu.star.root
  exact ⟨⟨T,hT,C,hC,hn.trans hr,Q,hQ,K,hsub,hk⟩⟩

namespace Skeleton
variable {w : Material E D → ℕ} (a : Skeleton g P W H R B w)

def nodes := stops (graph g P H) a.lines (gates g P H R a.more)
def chosen := ship P a.test
def quiet (U : Finset V) := Disjoint U a.nodes

theorem tested : a.test ⊆ material P W H :=
  a.keep.trans (union_subset (a.stem.sub.trans a.ordered.sub) a.sub)

theorem chosen_sub : a.chosen ⊆ W := extraction a.tested

theorem reads : Lift.detects g P a.chosen (rows id B) := a.audit.certified.real a.tested

theorem gates_sub : gates g P H R a.more ⊆ a.nodes := subset_union_left

theorem node_count : a.nodes.card ≤ 8*R.card := by
  apply a.stem.stop_bound.trans
  have h : (gates g P H R a.more).card ≤ 2*R.card+2*R.card :=
    (card_union_le ..).trans (Nat.add_le_add (g.important_bound _)
      ((vertices_bound _ _).trans (Nat.mul_le_mul_left 2 a.rank)))
  exact (Nat.mul_le_mul_left 2 h).trans_eq (by ring)

theorem avoiding (hu : a.quiet U) : Pins.avoids g R U :=
  fun _ hv hx => disjoint_left.mp hu hx (a.gates_sub (mem_union_left _ hv))

theorem true_wire (hu : a.quiet U) (he : e ∈ a.test)
    (hj : (graph g P H).jump (tag U) e ≠ 0) : e ∈ a.lines := by
  rcases mem_union.mp (a.keep he) with h|h
  · exact h
  have hh (x) (hx : x ∈ (graph g P H).vertices a.more) : x ∉ U :=
    fun h' => disjoint_left.mp hu h' (a.gates_sub (mem_union_right _ hx))
  have hv := (graph g P H).vertices_pair h
  exact (hj (by simp [R67.Net.jump,tag,hh _ hv.1,hh _ hv.2])).elim

end Skeleton
end
end R65.Supply.Activation
