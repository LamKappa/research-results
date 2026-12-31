import BOne.BendPerturb

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

variable {d p q k t T U a b x y ε : ℝ}
variable {I : Type*} {L : Filter I} {D P Q A B W V : I → ℝ}
  (g : Run L D P Q A B W d p q T U)
include g

theorem Run.fee_lim (hk : Tendsto V L (𝓝 k)) :
    Tendsto (fun i => feeDD (D i) (P i) (Q i) (V i)) L (𝓝 (feeDD d p q k)) :=
  ((curve_lim g.hd (g.hp.add g.hq)).mul ((hk.const_sub 1).pow 2)).add
    ((curve_lim g.hd (g.hp.sub g.hq)).mul ((hk.const_sub (-1)).pow 2))

theorem Run.accel_lim :
    Tendsto (fun i => accel (D i) (P i) (Q i)
      (tiltAt (D i) (P i) (Q i) (A i) (B i) (W i)) (A i) (B i) (W i)) L
      (𝓝 (accel d p q (tiltAt d p q T U 0) T U 0)) :=
  (g.moment_lim good_second g.tilt_lim).add ((g.he.const_mul π).mul (g.fee_lim g.tilt_lim))

theorem Run.test : ∀ᶠ i in L, ∃ k,
    rate (D i) (P i) (Q i) k (A i) (B i) (W i)=0 ∧
    0 < accel (D i) (P i) (Q i) k (A i) (B i) (W i) := by
  filter_upwards [g.live,g.normal_lim.eventually (lt_mem_nhds (normal_pos g.stay d)),
    g.accel_lim.eventually (lt_mem_nhds (at_zero g.stay d))]
    with i hi h1 h2 using ⟨_,perturbed hi _ _ h1,h2⟩

end BOne.Bend
