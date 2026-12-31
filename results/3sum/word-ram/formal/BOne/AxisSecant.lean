import BOne.AxisTransfer

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! The two simultaneous radial marks form a convex scalar curve. -/
variable {X K : Type} [MetricSpace X] [Field K] (T : ConeData X) (A : Prices.Atlas K X)
    {S : Finset X}

def two (S : Finset X) (x y : X) (t : ℝ) :=
  Diagonal.cost A (insert (T.scale t x) (insert (T.scale t y) S))

theorem two_mono (hs : T.vertex ∈ S) (x y : X) : MonotoneOn (two T A S x y) (Set.Ici 0) := by
  intro s h t _ he
  let U := insert (T.scale t x) (insert (T.scale t y) S)
  have hr : T.vertex ∈ U := mem_insert_of_mem (mem_insert_of_mem hs)
  have q : ∀ z ∈ insert (T.scale s x) (insert (T.scale s y) S), Reach U z := by
    intro z hz
    have hh {v : X} (hv : T.scale t v ∈ U) : Reach U (T.scale s v) := by
      rcases (show 0 ≤ s from h).eq_or_lt with h0|h0
      · rw [←h0,T.scale_zero]
        exact Reach.of_mem hr
      exact Reach.scaled T hr hv (h0.trans_le he) h0 he
    rcases mem_insert.mp hz with rfl|hz
    · exact hh (mem_insert_self ..)
    rcases mem_insert.mp hz with rfl|hz
    · exact hh (mem_insert_of_mem (mem_insert_self ..))
    exact Reach.of_mem (mem_insert_of_mem (mem_insert_of_mem hz))
  exact (Diagonal.mono_cost A subset_union_right).trans_eq (Radial.absorb A q)

theorem scale_path (x : X) {r s a b : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) :
    dist (T.scale r x) (T.scale (a*r+b*s) x) = b*dist (T.scale r x) (T.scale s x) ∧
    dist (T.scale (a*r+b*s) x) (T.scale s x) = (1-b)*dist (T.scale r x) (T.scale s x) := by
  have hm := add_nonneg (mul_nonneg ha hr) (mul_nonneg hb hs)
  rw [apart T hr hm,apart T hr hs,apart T hm hs,
    show r-(a*r+b*s)=b*(r-s) by linear_combination -r*he,
    show a*r+b*s-s=a*(r-s) by linear_combination s*he,
    abs_mul,abs_of_nonneg hb,abs_mul,abs_of_nonneg ha,
    show 1-b=a by linarith]
  constructor <;> ring

theorem two_convex (S : Finset X) (x y : X) :
    ConvexOn ℝ (Set.Ici 0) (two T A S x y) := by
  refine ⟨convex_Ici _,?_⟩
  intro r hr s hs a b ha hb he
  simp only [smul_eq_mul,two]
  have hh := convex_cost A (S:=insert (T.scale r x) (insert (T.scale r y) S))
    (U:=insert (T.scale s x) (insert (T.scale s y) S))
    (V:=insert (T.scale (a*r+b*s) x) (insert (T.scale (a*r+b*s) y) S))
    (insert_nonempty _ _) hb (by linarith) (by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact ⟨_,mem_insert_self ..,_,mem_insert_self ..,scale_path T x hr hs ha hb he⟩
      rcases mem_insert.mp hz with rfl|hz
      · exact ⟨_,mem_insert_of_mem (mem_insert_self ..),_,
          mem_insert_of_mem (mem_insert_self ..),scale_path T y hr hs ha hb he⟩
      exact ⟨z,mem_insert_of_mem (mem_insert_of_mem hz),
        z,mem_insert_of_mem (mem_insert_of_mem hz),by simp,by simp⟩)
  rwa [show 1-b=a by linarith] at hh

theorem two_zero (hs : T.vertex ∈ S) (x y : X) : two T A S x y 0 = Diagonal.cost A S := by
  simp [two,T.scale_zero,insert_eq_of_mem hs]

theorem two_bound (disc : Disciplined A) (S : Finset X) (x y : X) {t : ℝ}
    (ht : 0 ≤ t) : Diagonal.cost A S+inc A S (T.scale t x) ≤ two T A S x y t ∧
    two T A S x y t ≤ Diagonal.cost A S+inc A S (T.scale t x) + t * dist x y := by
  unfold inc two
  rw [add_sub_cancel,Finset.insert_comm]
  have hc := inc_near A disc (T.scale t y) (mem_insert_self (T.scale t x) S)
  rw [inc,dist_comm,distance T ht] at hc
  exact ⟨Diagonal.mono_cost _ (subset_insert _ _),by linarith only [hc]⟩

end BOne.Axis
