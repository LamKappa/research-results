module

public import OFT.Upper

/-! SRPT optimality without a scheduling oracle. At a fixed time and
for every subset of released jobs on the comparison side, some subset
of the same cardinality has no larger residual sum under SRPT. Zero
size components are admitted here for virtual chains. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {r p : ι → ℝ}
  {s v : State ι} {z : ι → ℝ → ℝ}

structure PartialService (r p : ι → ℝ) (z : ι → ℝ → ℝ) : Prop where
  start : ∀ i t, t ≤ r i → z i t = 0
  mono : ∀ i, Monotone (z i)
  le : ∀ i t, z i t ≤ p i
  cap : ∀ t u, t ≤ u → ∑ i, (z i u - z i t) ≤ u-t

theorem Feasible.partialService {B : Run ι} (b : Feasible r p B) :
    PartialService r p B.y := ⟨b.start,b.mono,b.upper,b.capacity⟩

theorem PartialService.subcap (b : PartialService r p z) {t u : ℝ} (h : t ≤ u) (S : Finset ι) :
    ∑ i ∈ S, (z i u - z i t) ≤ u-t :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    fun i _ _ => sub_nonneg.mpr (b.mono i h)).trans (b.cap _ _ h)

def batchAt (r : ι → ℝ) (t : ℝ) := univ.filter (fun i => r i ≤ t)
def alive (r p : ι → ℝ) (s : State ι) := univ.filter (fun i => r i ≤ s.t ∧ s.x i < p i)
def mass (p x : ι → ℝ) (S : Finset ι) := ∑ i ∈ S, (p i-x i)

@[simp] theorem mem_batchAt {t : ℝ} {i : ι} : i ∈ batchAt r t ↔ r i ≤ t := by simp [batchAt]
@[simp] theorem mem_alive {i : ι} : i ∈ alive r p s ↔ r i ≤ s.t ∧ s.x i < p i := by simp [alive]

omit [Fintype ι] in
theorem mass_nn {x : ι → ℝ} (h : ∀ i, x i ≤ p i) (S : Finset ι) :
    0 ≤ mass p x S := sum_nonneg fun i _ => sub_nonneg.mpr (h i)

def Dominates (r p : ι → ℝ) (z : ι → ℝ → ℝ) (s : State ι) :=
  ∀ S ⊆ batchAt r s.t, ∃ T ⊆ batchAt r s.t,
    T.card = S.card ∧ mass p s.x T ≤ mass p (fun i => z i s.t) S

theorem dominates_zero (b : PartialService r p z) (hr : ∀ i, 0 ≤ r i) :
    Dominates r p z (State.initial ι) := by
  intro S h
  exact ⟨S,h,rfl,by simp [State.initial,fun i => b.start i 0 (hr i)]⟩

def Lightest (r p : ι → ℝ) (s : State ι) (y : ι) :=
  y ∈ alive r p s ∧ ∀ j ∈ alive r p s, p y-s.x y ≤ p j-s.x j

structure ShortStep (r p : ι → ℝ) (s v : State ι) : Prop where
  dt : s.t ≤ v.t
  arrivals : ∀ i, s.t < r i → v.t ≤ r i
  zero : ∀ i, v.t ≤ r i → v.x i = 0
  upper : ∀ i, s.x i ≤ p i
  mono : ∀ i, s.x i ≤ v.x i
  serve : (alive r p s = ∅) ∨
    ∃ y, Lightest r p s y ∧ v.x y = s.x y + (v.t-s.t)

theorem ShortStep.select (e : ShortStep r p s v) {T : Finset ι}
    (ht : T ⊆ batchAt r s.t) (h : 0 < mass p s.x T) :
    ∃ U ⊆ batchAt r s.t, U.card = T.card ∧
      mass p v.x U ≤ mass p s.x T - (v.t-s.t) := by
  have he : ∃ j ∈ T, s.x j < p j := by
    by_contra! hn
    exact h.not_ge (sum_nonpos fun j hj => sub_nonpos.mpr (hn j hj))
  obtain ⟨j,hj,hj'⟩ := he
  have hm : j ∈ alive r p s := mem_alive.mpr ⟨mem_batchAt.mp (ht hj),hj'⟩
  rcases e.serve with h0 | ⟨y,⟨hy,hy'⟩,hx⟩
  · simp [h0] at hm
  have hd (U : Finset ι) (hu : y ∈ U) : mass p v.x U ≤ mass p s.x U - (v.t-s.t) := by
    have hb : ∑ i ∈ U.erase y, (p i-v.x i) ≤ ∑ i ∈ U.erase y, (p i-s.x i) :=
      sum_le_sum fun i _ => sub_le_sub_left (e.mono i) _
    unfold mass
    rw [←sum_erase_add _ (fun i => p i - v.x i) hu,←sum_erase_add _ (fun i => p i-s.x i) hu,hx]
    linarith
  by_cases hu : y ∈ T
  · exact ⟨T,ht,rfl,hd T hu⟩
  let U := insert y (T.erase j)
  have hu' : y ∉ T.erase j := fun h' => hu (mem_erase.mp h').2
  refine ⟨U,insert_subset (mem_batchAt.mpr (mem_alive.mp hy).1) ((erase_subset ..).trans ht),
    (card_insert_of_notMem hu').trans (card_erase_add_one hj),
    (hd U (mem_insert_self ..)).trans (sub_le_sub_right ?_ _)⟩
  rw [mass,mass,sum_insert hu',←sum_erase_add _ (fun i => p i-s.x i) hj,add_comm]
  exact add_le_add le_rfl (hy' _ hm)

theorem ShortStep.old (e : ShortStep r p s v) (b : PartialService r p z)
    (a : Dominates r p z s) {S : Finset ι} (hs : S ⊆ batchAt r s.t) :
    ∃ U ⊆ batchAt r s.t, U.card = S.card ∧
      mass p v.x U ≤ mass p (fun i => z i v.t) S := by
  obtain ⟨T,ht,hc,hh⟩ := a _ hs
  rcases le_or_gt (mass p s.x T) 0 with h|h
  · exact ⟨T,ht,hc,(sum_le_sum (s:=T) fun i _ => sub_le_sub_left (e.mono i) (p i)).trans
      (h.trans (mass_nn (fun i => b.le i v.t) S))⟩
  obtain ⟨U,hu,hu',hd⟩ := e.select ht h
  refine ⟨U,hu,hu'.trans hc,hd.trans ?_⟩
  have he := b.subcap e.dt S
  unfold mass at *
  simp only [sum_sub_distrib] at he hh ⊢
  linarith

theorem ShortStep.next (e : ShortStep r p s v) (b : PartialService r p z)
    (a : Dominates r p z s) : Dominates r p z v := by
  intro S hs
  let D := S.filter (fun i => r i ≤ s.t)
  let N := S \ D
  have hd : D ⊆ batchAt r s.t := fun _ hi => mem_batchAt.mpr (mem_filter.mp hi).2
  have hn (i : ι) (hi : i ∈ N) : s.t < r i :=
    lt_of_not_ge fun hh => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hh⟩)
  have he : mass p v.x N = mass p (fun i => z i v.t) N := by
    refine sum_congr rfl (fun i hi => ?_)
    simp only [e.zero i (e.arrivals i (hn i hi)),b.start i _ (e.arrivals i (hn i hi))]
  obtain ⟨U,hu,hc,hh⟩ := e.old b a hd
  have hu' : U ⊆ batchAt r v.t := fun _ hi => mem_batchAt.mpr ((mem_batchAt.mp (hu hi)).trans e.dt)
  have dj : Disjoint N U := disjoint_left.mpr fun i hi hj => (hn i hi).not_ge (mem_batchAt.mp (hu hj))
  refine ⟨N ∪ U,union_subset (sdiff_subset.trans hs) hu',?_,?_⟩
  · rw [card_union_of_disjoint dj,hc]
    exact card_sdiff_add_card_eq_card (filter_subset ..)
  · have hd' : D ⊆ S := filter_subset ..
    rw [mass,mass,sum_union dj,←sum_sdiff (f:=fun i => p i-z i v.t) hd']
    exact add_le_add he.le hh

theorem Dominates.count (d : Dominates r p z s) (ha : ∀ i, s.x i ≤ p i)
    (b : PartialService r p z) :
    (alive r p s).card ≤ (alive r p (atTime z s.t)).card := by
  let U := batchAt r s.t
  let S := U \ alive r p (atTime z s.t)
  have hs : mass p (fun i => z i s.t) S = 0 := by
    refine sum_eq_zero (fun i hi => ?_)
    have hh := mem_sdiff.mp hi
    have he : p i ≤ z i s.t := le_of_not_gt fun hn =>
      hh.2 (mem_alive.mpr ⟨mem_batchAt.mp hh.1,hn⟩)
    exact sub_eq_zero.mpr (he.antisymm (b.le i _))
  obtain ⟨T,ht,hc,he⟩ := d S sdiff_subset
  have hsub : T ⊆ U \ alive r p s := by
    intro i hi
    refine mem_sdiff.mpr ⟨ht hi,fun hm => ?_⟩
    have hh : 0 < mass p s.x T := sum_pos' (fun j _ => sub_nonneg.mpr (ha j))
      ⟨i,hi,sub_pos.mpr (mem_alive.mp hm).2⟩
    exact hh.not_ge (he.trans_eq hs)
  have h1 : alive r p s ⊆ U := fun i hi => mem_batchAt.mpr (mem_alive.mp hi).1
  have h2 : alive r p (atTime z s.t) ⊆ U := fun i hi => mem_batchAt.mpr (mem_alive.mp hi).1
  have h3 := card_le_card hsub
  have h4 := card_sdiff_add_card_eq_card h1
  have h5 := card_sdiff_add_card_eq_card h2
  unfold S at hc
  omega

end OFT
