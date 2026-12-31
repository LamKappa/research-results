import BOne.BendStrict
import BOne.CellObstruction

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! Return to the original threshold coordinates using exactly
opposite displacements. The auxiliary average p stays positive for
both directions. -/
variable {d p q k t T U a b x y ε : ℝ}

def mid (x y : ℝ) := (x+y)/2
def off (x y : ℝ) := (x-y)/2

theorem bisector (h : Cell.Admissible d a b x y) :
    Window (mid x y) (off x y) (tip a) (tip b) := by
  obtain ⟨h1,h2,h3⟩ := tips h.angle h.actual
  exact ⟨half_pos h.total,h1,h2.le,h3.1,h3.2,strict_tip h.angle h.left h.right⟩

theorem tip_permitted (h : Cell.Admissible d a b x y) : b ∈ Icc (0:ℝ) (π/2) :=
  ⟨h.actual.1,h.actual.2.trans h.angle.2.le⟩

theorem transform_price (d k ε : ℝ) (ha : a ∈ Icc (0:ℝ) (π/2))
    (hb : b ∈ Icc (0:ℝ) (π/2)) (hp : 0 < p) (q : ℝ) :
    price d p q k (tip a) (tip b) ε = π * Cell.obstacle d a b (p+q) (p-q) ε := by
  rw [price,both,sector_area d q k hp ha,sector_area d q k hp hb]
  unfold fee value Cell.obstacle
  ring

theorem unlock (h : Cell.Admissible d a b x y)
    (he : rate d (mid x y) (off x y) k (tip a) (tip b) ε=0)
    (ha : 0 < accel d (mid x y) (off x y) k (tip a) (tip b) ε) :
    ¬ Cell.Locked d a b x y ε := by
  let p := mid x y
  let q := off x y
  have hp : 0 < p := (bisector h).hp
  have hn : ∀ᶠ u : ℝ in 𝓝 0, 0 < p-k*u ∧ 0 < p-k*(-u) := by
    have h1 : Continuous (fun u => p-k*u) := by fun_prop
    have h2 : Continuous (fun u => p-k*(-u)) := by fun_prop
    exact (h1.continuousAt.eventually (lt_mem_nhds (by simpa using hp))).and
      (h2.continuousAt.eventually (lt_mem_nhds (by simpa using hp)))
  have ht : Tendsto (fun u : ℝ => ((1-k)*u,(-1-k)*u)) (𝓝[>] 0) (𝓝 (0,0)) := by
    have hc : Continuous (fun u : ℝ => ((1-k)*u,(-1-k)*u)) := by fun_prop
    simpa using hc.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0) |>.tendsto
  intro hc
  have hv := ht.eventually hc
  obtain ⟨u,⟨h1,h2⟩,⟨h3,h4⟩,h5⟩ := ((actual_steps (bisector h) he ha).and
    ((hn.filter_mono nhdsWithin_le_nhds).and hv)).exists
  have f := fun {p} (hp : 0 < p) => transform_price d k ε
    (Ioo_subset_Icc_self h.angle) (tip_permitted h) hp
  change price d p q k (tip a) (tip b) ε <
    price d (p-k*u) (q+u) k (tip a) (tip b) ε at h1
  change price d p q k (tip a) (tip b) ε <
    price d (p-k*(-u)) (q+ -u) k (tip a) (tip b) ε at h2
  rw [f hp,f h3,mul_lt_mul_iff_right₀ pi_pos] at h1
  rw [f hp,f h4,mul_lt_mul_iff_right₀ pi_pos] at h2
  have he1 : p+q=x := by unfold p q mid off;ring
  have he2 : p-q=y := by unfold p q mid off;ring
  rw [he1,he2,show p-k*u+(q+u)=x+(1-k)*u by linarith only [he1],
    show p-k*u-(q+u)=y+(-1-k)*u by linarith only [he2]] at h1
  rw [he1,he2,show p-k*(-u)+(q+ -u)=x+ -((1-k)*u) by linarith only [he1],
    show p-k*(-u)-(q+ -u)=y+ -((-1-k)*u) by linarith only [he2]] at h2
  exact (lt_min h1 h2).not_ge h5

end BOne.Bend
