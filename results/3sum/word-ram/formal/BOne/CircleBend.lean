import BOne.CircleRemainder

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real

/-! Uniformly positive supporting curvature, including an opposed
spectator pair. No differentiability claim on an extremal price. -/
def coefficient (a b σ x y : ℝ) := σ*(1-b)*(span a x y/span b x y)^2
def bend (a b σ ρ x y h : ℝ) :=
  2*(1-a)*accel a x y h - coefficient a b σ x y*accel b x y h - ρ * tax a x y h
def linear (a b σ ρ x y : ℝ) :=
  2*(1-a)*tilt a x y - coefficient a b σ x y*tilt b x y + ρ*(span a x y/x)^2
def allowance (c : ℝ) := (c^2/64)/cap c

structure Box (a b σ ρ c x y : ℝ) : Prop where
  ha : 0 ≤ a
  ha' : a ≤ 1/2
  hab : a ≤ b
  hb : b ≤ 1
  hs : 0 ≤ σ
  hs' : σ ≤ 1
  hp : 0 ≤ ρ
  hc : 0 < c
  hx : x ∈ Icc c 1
  hy : y ∈ Icc c 1
  margin : ρ < allowance c

variable {a b σ ρ c x y : ℝ}

theorem allowance_pos (hc : 0 < c) : 0 < allowance c := by unfold allowance cap;positivity

namespace Box
variable (H : Box a b σ ρ c x y)
include H

theorem pos_x : 0 < x := H.hc.trans_le H.hx.1
theorem pos_y : 0 < y := H.hc.trans_le H.hy.1
theorem less : a < 1 := H.ha'.trans_lt (by norm_num)
theorem pos : 0 < obstacle a b σ ρ x y :=
  obstacle_pos H.pos_x H.pos_y H.less H.hab H.hb H.hs' H.hp

theorem coefficient_le : 0 ≤ coefficient a b σ x y ∧ coefficient a b σ x y ≤ 1-a := by
  have h : span a x y/span b x y ≤ 1 :=
    (div_le_one (span_pos b H.pos_x H.pos_y)).mpr
      (add_le_add le_rfl (chord_order H.hab H.pos_x.le H.pos_y.le))
  have h1 := div_pos (span_pos a H.pos_x H.pos_y) (span_pos b H.pos_x H.pos_y)
  have h2 := sub_nonneg.mpr H.hb
  have h3 := mul_nonneg H.hs h2
  exact ⟨mul_nonneg h3 (sq_nonneg _),
    (mul_le_of_le_one_right h3 (pow_le_one₀ h1.le h)).trans
      ((mul_le_of_le_one_left h2 H.hs').trans (sub_le_sub_left H.hab _))⟩

theorem central : 0 < bend a b σ ρ x y 0 := by
  have h0 := H.hc
  have h1 := accel_margin H.ha H.ha' h0 H.hx H.hy
  have hg := H.margin
  rw [allowance,lt_div_iff₀ (show 0 < cap c by unfold cap;positivity)] at hg
  have h2 := mul_le_mul_of_nonneg_left (tax_bound H.ha H.ha' h0 H.hx H.hy) H.hp
  have h3 := accel_order H.ha H.hab H.hb H.pos_x H.pos_y
  have h4 := mul_le_mul H.coefficient_le.2 h3.2 h3.1 (sub_nonneg.mpr H.less.le)
  have hv : 1/2 ≤ 1-a := by linarith only [H.ha']
  have hw := mul_le_mul hv h1 (by positivity : 0 ≤ c^2/32) (sub_nonneg.mpr H.less.le)
  unfold bend
  linarith only [h2,h4,hw,hg]

theorem local_pos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < bend a b σ ρ x y t := by
  have acc {e : ℝ} (he : 0 ≤ e) : ContinuousAt (accel e x y) 0 :=
    ((continuousAt_const.sub ((speed_cont he H.pos_x H.pos_y).pow 2)).div_const _)
  have ht : ContinuousAt (bend a b σ ρ x y) 0 :=
    (((acc H.ha).const_mul _).sub ((acc (H.ha.trans H.hab)).const_mul _)).sub
      ((tax_cont H.ha H.pos_x H.pos_y).const_mul _)
  exact ht.eventually (lt_mem_nhds H.central)
end Box

end BOne.Circle
