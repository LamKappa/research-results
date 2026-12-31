import BOne.CellConvergence

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! The limit of the lower tests contains only one singleton. The
other two cancel against their actual Gaussian pair. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] {δ ρ C η ε : ℝ}
variable (D : Series K δ ρ C ε) {v : Profile}

def scoreTest (d θ x y z a b c r s t ε : ℝ) :=
  solo d x + jointTail d y z θ - jointTail d y z a - jointTail d z x b - jointTail d x y c -
  ε*(rate ε r * kernel d (x^2) + rate ε s * kernel d (y^2) + rate ε t * kernel d (z^2))

def Profile.test (v : Profile) (h k a b c r s t ε : ℝ) :=
  scoreTest v.d v.α v.x (v.y+h) (v.z+k) a b c r s t ε

def Profile.center (v : Profile) (ε : ℝ) := v.test 0 0 v.a v.b v.c v.r v.s v.t ε

theorem Series.limit (h : Follows D.photos v) (u w : ℝ)
    {a b c r s t : ℕ → ℝ} {A B F R S T : ℝ}
    (ha : Approaches a A) (hb : Approaches b B) (hc : Approaches c F)
    (hr : Approaches r R) (hs : Approaches s S) (ht : Approaches t T)
    (ma : ∀ n, a n ∈ Set.Icc (0:ℝ) π) (mb : ∀ n, b n ∈ Set.Icc (0:ℝ) π)
    (mc : ∀ n, c n ∈ Set.Icc (0:ℝ) π) (pR : 0 < R) (pS : 0 < S) (pT : 0 < T) :
    Approaches (fun n => (D.p n).test (D.w n) u w (a n) (b n) (c n) (r n) (s n) (t n) ε)
      (v.test u w A B F R S T ε) := by
  have f := D.first u
  have g := D.second w
  have hy := h.y.add_const u
  have hz := h.z.add_const w
  have hu := wobble_limit D.shrink u
  have hw := wobble_limit D.shrink w
  have L1 := Tracks.one D h D.pivot h.x D.shrink
  have L2 := Tracks.both D h f hy hu g hz hw h.α (fun _ => opp_range _)
  have L3 := Tracks.both D h f hy hu g hz hw ha ma
  have L4 := Tracks.both D h g hz hw D.pivot h.x D.shrink hb mb
  have L5 := Tracks.both D h D.pivot h.x D.shrink f hy hu hc mc
  have B1 := (limit_rate hr pR ε).mul (Tracks.bill D h D.pivot h.x D.shrink)
  have B2 := (limit_rate hs pS ε).mul (Tracks.bill D h f hy hu)
  have B3 := (limit_rate ht pT ε).mul (Tracks.bill D h g hz hw)
  have hh := ((((L1.add L2).sub L3).sub L4).sub L5).sub
    (((B1.add B2).add B3).const_mul ε)
  refine hh.congr' (Eventually.of_forall fun n => ?_)
  simp only [Sample.test,Sample.actualPair,Series.photos,Sample.photo,twoMiss,trial,fee]
  ring

theorem Series.center (h : Follows D.photos v) (ht : Interior v δ ρ) :
    Approaches (fun n => (D.p n).center (D.w n) ε) (v.center ε) :=
  D.limit h 0 0 h.a h.b h.c h.r h.s h.t
    (fun _ => interior_range ..) (fun _ => interior_range ..) (fun _ => interior_range ..)
    ht.triangle.hi ht.triangle.hj ht.triangle.hk

theorem Series.fixed (h : Follows D.photos v) (u w : ℝ) {a b c r s t : ℝ}
    (ht : Triangle a b c r s t) :
    Approaches (fun n => (D.p n).test (D.w n) u w a b c r s t ε) (v.test u w a b c r s t ε) :=
  D.limit h u w tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    (fun _ => ht.ha) (fun _ => ht.hb) (fun _ => ht.hc) ht.hi ht.hj ht.hk

end BOne.Cell
