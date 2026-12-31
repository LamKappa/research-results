import BOne.CellTight

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Real and planar readings with the same signs and the same
horizontal components. They are unnormalized. -/
open Planar
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable {H : Frame T E}

def realThree (h : CATZero X) (A : Prices.Atlas K X) (H : Frame T E)
    (N : Finset E) (e : E) (x y z : X) (i j k : E) :=
  probe H A N e {H.place h i x,H.place h j y,H.place h k z}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
def flatThree (N : Finset E) (e : E) (u v w : Plane) (i j k : E) :=
  flatProbe N e {Planar.join i u,Planar.join j v,Planar.join k w}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem real_cycle (h : CATZero X) (A : Prices.Atlas K X) (H : Frame T E)
    (N : Finset E) (e : E) (x y z : X) (i j k : E) :
    realThree h A H N e y z x j k i = realThree h A H N e x y z i j k := by
  unfold realThree
  congr 1
  ext t
  simp only [mem_insert,mem_singleton]
  tauto

omit [BorelSpace E] in
theorem flat_cycle (N : Finset E) (e : E) (u v w : Plane) (i j k : E) :
    flatThree N e v w u j k i = flatThree N e u v w i j k := by
  unfold flatThree
  congr 1
  ext t
  simp only [mem_insert,mem_singleton]
  tauto

variable {x y z : X} {u v w : Plane} {a b c : ℝ}

structure Data (H : Frame T E) (x y z : X) (u v w : Plane) (a b c : ℝ) : Prop where
  hx : H.Vert x
  hy : H.Vert y
  hz : H.Vert z
  hu : ‖u‖^2=T.normSq x
  hv : ‖v‖^2=T.normSq y
  hw : ‖w‖^2=T.normSq z
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  stationary : Median.stationary T a b c x y z
  balance : a • u+b • v+c • w=0

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Data.cycle (D : Data H x y z u v w a b c) :
    Data H y z x v w u b c a :=
  ⟨D.hy,D.hz,D.hx,D.hv,D.hw,D.hu,D.hb,D.hc,D.ha,
    fun q => by linarith only [D.stationary q],by rw [add_comm _ (a • u),←add_assoc,D.balance]⟩

theorem Data.zero (D : Data H x y z u v w a b c) (h : CATZero X)
    {A : Prices.Atlas K X} (fl : Flat K) (disc : Disciplined A) (hom : Homogeneous T A)
    (N : Finset E) (e i j k : E) (hn : T.normSq x = 0) :
    realThree h A H N e x y z i j k = flatThree N e u v w i j k := by
  obtain ⟨hx,hu,fit⟩ := Cell.null h D.stationary D.hb D.hc hn D.hu D.hv D.hw D.balance
  have q := pair_eval H h fl disc hom (insert i N) e j k D.hy D.hz fit
  rw [realThree,hx,H.at_vertex,flatThree,hu]
  simp only [probe,base,flatProbe,bare,image_insert,insert_union,union_insert] at q ⊢
  convert! q using 1 <;> congr 1 <;> ext <;> simp <;> tauto

end BOne.Cell
