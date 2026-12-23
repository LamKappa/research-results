module

public import OFT.Slices
public import OFT.Dominance

/-! Virtual operation coordinates of a physical service vector.
Cardinality comparison is pointwise, so completion times for
zero padding are unnecessary. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {I : Instance ι} {s : State ι} {m : ℕ}
  {i : ι} {j : ι × Fin m} {B : Run ι}

namespace Instance

def vr (I : Instance ι) (m : ℕ) (j : ι × Fin m) := I.r j.1
def vp (I : Instance ι) (m : ℕ) (j : ι × Fin m) := width (I.g j.1) j.2
def project (I : Instance ι) (m : ℕ) (s : State ι) : State (ι × Fin m) :=
  ⟨s.t,fun j => slice (I.g j.1) (s.x j.1) j.2⟩
def virtualY (I : Instance ι) (m : ℕ) (B : Run ι) (j : ι × Fin m) (v : ℝ) :=
  slice (I.g j.1) (B.y j.1 v) j.2
def living (I : Instance ι) (m : ℕ) (s : State ι) :=
  alive (I.vr m) (I.vp m) (I.project m s)

omit [Fintype ι] in
theorem project_zero (I : Instance ι) (m : ℕ) :
    I.project m (State.initial ι) = State.initial (ι × Fin m) := by
  unfold project State.initial
  congr 1
  funext j;exact slice_zero (I.pos _) _

theorem virtual_service (b : Feasible I.r I.p B) (hm : ∀ i, (I.g i).length ≤ m) :
    PartialService (I.vr m) (I.vp m) (I.virtualY m B) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j t ht
    rw [virtualY,b.start _ _ ht,slice_zero (I.pos _)]
  · exact fun j _ _ h => slice_mono (I.pos _) _ (b.mono _ h)
  · exact fun _ _ => slice_upper (I.pos _) _ (b.upper _ _)
  · intro t u ht
    rw [Fintype.sum_prod_type]
    simp only [virtualY,sum_sub_distrib,
      fun i => slice_sum (hm i) (b.nn i t) (b.upper i t),
      fun i => slice_sum (hm i) (b.nn i u) (b.upper i u)]
    simpa only [sum_sub_distrib] using b.capacity t u ht

theorem OK.living_parent (_hs : I.OK s) (hj : j ∈ I.living m s) : j.1 ∈ I.live s := by
  obtain ⟨hr,hp⟩ := mem_alive.mp hj
  refine mem_live.mpr ⟨hr,lt_of_not_ge ?_⟩
  intro he
  exact hp.ne (slice_full (I.pos _) ((edge_sum (I.pos _) _).trans he))

omit [Fintype ι] in
theorem OK.project_upper (hs : I.OK s) (m : ℕ) (j : ι × Fin m) :
    (I.project m s).x j ≤ I.vp m j :=
  slice_upper (I.pos _) _ (hs.le _)

def index (I : Instance ι) (s : State ι) (i : ι) :=
  ((I.board s).op i).pre.length

theorem OK.index_lt (hs : I.OK s) (hm : ∀ i, (I.g i).length ≤ m)
    (hi : i ∈ I.live s) : I.index s i < m :=
  (hs.fit hi).index.trans_le (hm _)

theorem OK.live_slice (hs : I.OK s) (hi : i ∈ I.live s) (hk : I.index s i < m) :
    (i,⟨I.index s i,hk⟩) ∈ I.living m s := by
  refine mem_alive.mpr ⟨(mem_live.mp hi).1,sub_pos.mp ?_⟩
  have hf := hs.fit hi
  exact (sub_pos.mpr hf.hi).trans_eq hf.gap.symm

theorem OK.cover (hs : I.OK s) (hm : ∀ i, (I.g i).length ≤ m) :
    (I.living m s).image Prod.fst = I.live s := by
  ext i
  rw [mem_image]
  exact ⟨fun ⟨j,hj,he⟩ => he ▸ hs.living_parent hj,
    fun hi => ⟨_,hs.live_slice hi (hs.index_lt hm hi),rfl⟩⟩

theorem OK.count_lb (hs : I.OK s) (hm : ∀ i, (I.g i).length ≤ m) :
    (I.live s).card ≤ (I.living m s).card :=
  (congrArg Finset.card (hs.cover hm)).ge.trans card_image_le

theorem OK.count_ub (hs : I.OK s) (m : ℕ) : (I.living m s).card ≤ m*(I.live s).card := by
  have he : I.living m s ⊆ I.live s ×ˢ (univ : Finset (Fin m)) :=
    fun j hj => mem_product.mpr ⟨hs.living_parent hj,mem_univ _⟩
  simpa [card_product,mul_comm] using card_le_card he

theorem at_ok (b : Feasible I.r I.p B) {t : ℝ} (ht : 0 ≤ t) : I.OK (atTime B.y t) :=
  ⟨ht,fun i => b.nn i _,fun i => b.upper i _,fun i h => b.start i _ h⟩

end Instance
end OFT
