import BOne.CellExchange

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Once the second and third weights exceed twice the penalty,
the comparison is valid even if the first weight is very small. -/
open Gauss Real Tilt
variable {δ ρ C ε : ℝ} {v : Profile}

theorem share_lim {I : Type*} {l : Filter I} {a b c : I → ℝ}
    (h : Interior v δ ρ) (ha : Tendsto a l (𝓝 v.a)) (hb : Tendsto b l (𝓝 v.b))
    (hc : Tendsto c l (𝓝 v.c)) : Tendsto (fun i => share (a i) (b i) (c i)) l (𝓝 v.r) := by
  rw [←h.first_share]
  have h1 := (continuous_sin.tendsto _).comp ha
  have h2 := (continuous_sin.tendsto _).comp hb
  have h3 := (continuous_sin.tendsto _).comp hc
  exact h1.div ((h1.add h2).add h3) h.sine_positive.ne'

theorem Contact.shift (q : Contact v δ ρ C ε) (hs : 2*ε < v.s) (ht : 2*ε < v.t)
    {u : ℝ} (hu : 0 < u) (hn : Nearby v ε C (v.a+u) (v.b-u) v.c)
    (hs' : 2*ε < share (v.b-u) v.c (v.a+u)) (ht' : 2*ε < share v.c (v.a+u) (v.b-u)) :
    Gauss.sector v.d v.y v.z v.a+Gauss.sector v.d v.z v.x v.b ≤
      Gauss.sector v.d v.y v.z (v.a+u)+Gauss.sector v.d v.z v.x (v.b-u) := by
  have e : v.a+u+(v.b-u)+v.c=π := by linarith only [q.sum]
  have h := q.amax hn e
  have hh := hn.triangle e
  have h1 : v.r ≤ share (v.a+u) (v.b-u) v.c := by
    rw [←q.first_share]
    exact share_monotone ⟨q.pa,q.lt_pi⟩ ⟨q.pb,q.cycle.lt_pi⟩ ⟨q.pc,q.cycle.cycle.lt_pi⟩
      q.sum hu.le hn.pa.2 hn.pb.1
  have hr := rate_mono q.he q.triangle.hi h1
  simp only [Profile.bid,Profile.center,Profile.test,add_zero,scoreTest,
    rate_eq hh.hj hs'.le,rate_eq hh.hk ht'.le,rate_eq q.triangle.hj hs.le,
    rate_eq q.triangle.hk ht.le,jointTail] at h
  linarith only [h,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr
    (kernel_bounds v.d (v.x^2)).1.le) q.he.le]

def Profile.heightA (v : Profile) := integrand v.d v.y v.z v.a

theorem Contact.order (q : Contact v δ ρ C ε) (hs : 2*ε < v.s) (ht : 2*ε < v.t) :
    v.cycle.heightA ≤ v.heightA := by
  have hz : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha : Tendsto (fun u => v.a+u) (𝓝[>] 0) (𝓝 v.a) := by
    simpa only [add_zero] using hz.const_add v.a
  have hb : Tendsto (fun u => v.b-u) (𝓝[>] 0) (𝓝 v.b) := by
    simpa only [sub_zero] using hz.const_sub v.b
  have hc : Tendsto (fun _ : ℝ => v.c) (𝓝[>] 0) (𝓝 v.c) := tendsto_const_nhds
  apply positive_variation (a:=v.a) (b:=v.b) ⟨q.pa,q.lt_pi⟩ ⟨q.pb,q.cycle.lt_pi⟩
  filter_upwards [self_mem_nhdsWithin,q.toInterior.nearby q.he q.hc ha hb hc,
    (share_lim q.cycle.toInterior hb hc ha).eventually (lt_mem_nhds hs),
    (share_lim q.cycle.cycle.toInterior hc ha hb).eventually (lt_mem_nhds ht)]
    with u hu hn h1 h2 using q.shift hs ht hu hn h1 h2

end BOne.Cell
