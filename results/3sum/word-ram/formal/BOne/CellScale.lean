import BOne.CellThree
import BOne.PlanarShadow

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Equal changes of scale in a horizontal and transverse score
preserve the sign of the score and the true derivative. -/
open Planar
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable {H : Frame T E} {x y z : X} {u v w : Plane} {a b c r s t : ℝ}

theorem Data.scale (D : Data H x y z u v w a b c) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    Data H (T.scale r x) (T.scale s y) (T.scale t z) (r • u) (s • v) (t • w)
      (a/r) (b/s) (c/t) :=
  ⟨fun i => by rw [T.pairing_scale_right hr.le,D.hx,mul_zero],
    fun i => by rw [T.pairing_scale_right hs.le,D.hy,mul_zero],
    fun i => by rw [T.pairing_scale_right ht.le,D.hz,mul_zero],
    scale_norm T hr D.hu,scale_norm T hs D.hv,scale_norm T ht D.hw,
    div_pos D.ha hr,div_pos D.hb hs,div_pos D.hc ht,scale_balance hr hs ht D.stationary,
    scale_sum hr hs ht D.balance⟩

theorem Data.mult (D : Data H x y z u v w a b c) (hr : 0 < r) :
    Data H x y z u v w (r*a) (r*b) (r*c) := by
  refine ⟨D.hx,D.hy,D.hz,D.hu,D.hv,D.hw,mul_pos hr D.ha,mul_pos hr D.hb,mul_pos hr D.hc,
    fun q => ?_,?_⟩
  · linarith only [mul_nonpos_of_nonneg_of_nonpos hr.le (D.stationary q)]
  rw [mul_smul,mul_smul,mul_smul,←smul_add,←smul_add,D.balance,smul_zero]

theorem j_insert {A : Prices.Atlas K X} (disc : Disciplined A)
    {S : Finset X} (hs : T.vertex ∈ S) (x e : X) (hr : 0 < r) :
    J A T (insert (T.scale r x) S) e = J A T (insert x S) e := by
  have hm (z : X) (hz : z ∈ S) (u : X) :
      ∃ a : ℝ, 0 < a ∧ T.scale a z ∈ insert u S :=
    ⟨1,one_pos,by rw [T.scale_one];exact mem_insert_of_mem hz⟩
  apply le_antisymm
  · apply j_aligned A T disc (mem_insert_of_mem hs) (mem_insert_of_mem hs)
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨r,hr,mem_insert_self ..⟩
    exact hm z hz _
  apply j_aligned A T disc (mem_insert_of_mem hs) (mem_insert_of_mem hs)
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · refine ⟨r⁻¹,by positivity,?_⟩
    rw [T.scale_mul (by positivity) hr.le,inv_mul_cancel₀ hr.ne',T.scale_one]
    exact mem_insert_self ..
  exact hm z hz _

theorem real_scale (h : CATZero X) {A : Prices.Atlas K X} (disc : Disciplined A)
    (H : Frame T E) (N : Finset E) (e : E) (x y z : X) (i j k : E)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) :
    realThree h A H N e (T.scale r x) (T.scale s y) (T.scale t z) (r • i) (s • j) (t • k) =
      realThree h A H N e x y z i j k := by
  have h0 : T.vertex ∈ base H N := mem_insert_self ..
  simp only [realThree,probe,union_insert,←H.scale h _ _ hr.le,←H.scale h _ _ hs.le,
    ←H.scale h _ _ ht.le]
  rw [j_insert disc (mem_insert_of_mem (mem_union_left _ h0)) _ _ hr]
  rw [insert_comm (H.place h i x),insert_comm (H.place h i x),
    j_insert disc (mem_insert_of_mem (mem_union_left _ h0)) _ _ hs]
  have eq (p : X) (u v : X) : insert u (insert v (base H N ∪ {p})) =
      insert p (insert u (insert v (base H N))) := by
    ext a; simp;tauto
  rw [eq,eq,j_insert disc (mem_insert_of_mem (mem_insert_of_mem h0)) _ _ ht]

end BOne.Cell
