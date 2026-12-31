import BOne.CellWidth

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Horizontal sign tests and exact single- and two-spectator charges. -/
open Planar
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {h : CATZero X} {A : Prices.Atlas K X} {x y : X} {p q : Plane}
  (H : Frame T E)

def base (N : Finset E) := insert T.vertex (N.image H.emb)
def bare (N : Finset E) := insert 0 (N.image fun v => Planar.join v (0:Plane))
def probe (A : Prices.Atlas K X) (N : Finset E) (e : E) (S : Finset X) :=
  J A T (base H N ∪ S) (H.emb e)

def flatProbe (N : Finset E) (e : E) (S : Finset (Planar.Product E)) :=
  Width.shade (bare N ∪ S) (Planar.join e 0)
def mass (N : Finset E) (e : E) := flatProbe N e ∅

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem initial (N : Finset E) (S : Finset X) : T.vertex ∈ base H N ∪ S :=
  mem_union_left _ (mem_insert_self ..)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem bare_image (R : Realization T h x y p q) (N : Finset E) :
    (bare N).image (R.map H) = base H N := by
  rw [bare,image_insert,R.apex,image_image,base]
  rw [show R.map H ∘ (fun v => Planar.join v (0:Plane)) = H.emb from
    funext fun v => R.horizon H v]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
theorem patch_bare (p q : Plane) (N : Finset E) :
    (↑(bare N) : Set _) ⊆ patch E p q := by
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · exact wedge_zero
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  exact wedge_zero

theorem pair_eval (h : CATZero X) (fl : Flat K) (disc : Disciplined A) (hom : Homogeneous T A)
    (N : Finset E) (e u v : E) (hx : H.Vert x) (hy : H.Vert y)
    (fit : Match T x y p q) :
    probe H A N e {H.place h u x,H.place h v y} =
      flatProbe N e {Planar.join u p,Planar.join v q} := by
  obtain ⟨R⟩ := fit.exists_chart h
  let S := bare N ∪ {Planar.join u p,Planar.join v q}
  have h0 : 0 ∈ S := mem_union_left _ (mem_insert_self ..)
  have hs : (S:Set _) ⊆ patch E p q := by
    intro z hz
    rcases mem_union.mp hz with hl|hr
    · exact patch_bare _ _ _ hl
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact wedge_left
    exact wedge_right
  have hp := patch_J fl disc hom R hx hy fit h0 hs e
  have hm : S.image (R.map H) = base H N ∪ {H.place h u x,H.place h v y} := by
    rw [show S = bare N ∪ {Planar.join u p,Planar.join v q} from rfl,image_union,
      bare_image,image_insert,image_singleton,R.tip_left,R.tip_right]
  rw [hm] at hp
  exact hp

theorem empty_eval (h : CATZero X) (fl : Flat K) (disc : Disciplined A)
    (hom : Homogeneous T A) (N : Finset E) (e : E) :
    probe H A N e ∅ = mass N e := by
  have hz : H.Vert T.vertex := fun _ => by rw [T.pairing_comm,T.pairing_vertex]
  have fit : Match T T.vertex T.vertex 0 0 := ⟨by simp,by simp,by simp⟩
  obtain ⟨R⟩ := fit.exists_chart h
  have q := patch_J fl disc hom R hz hz fit (show 0 ∈ bare N from mem_insert_self ..)
    (patch_bare _ _ _) e
  rw [bare_image] at q
  simpa only [probe,mass,flatProbe,union_empty] using q

end BOne.Cell
