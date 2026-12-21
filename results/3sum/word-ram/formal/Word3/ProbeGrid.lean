import Word3.ProbeAxes
import Word3.ProbeThin

/-! Integral rate accounting on the source's 1/16000000 grid, with a
repetition count a and z = 2^(m*a). Fixed parameters precede the input.
The eventual lower bound on a will also pay for p^rankOrder. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
namespace Word3.Probe.Axes
open Orbit Orbit.Shifts

variable {p m a z : ℕ}

def rankOrder := 3*Scale.reserve
def initialRows (p m a : ℕ) := highRows p m a + lowRows p m a
def tailRows (p m a : ℕ) := Scale.tailRows p m * a
def bitsPer (p m a : ℕ) := ell p (directRows p m a)
def cap (z : ℕ) := z^832001

structure Grid (p m a z : ℕ) : Prop where
  block : Scale.LargeBlock p m
  minP : 2^Scale.precision ≤ p
  copies : 58 ≤ a
  root : z = 2^(m*a)

namespace Grid
variable (h : Grid p m a z)

theorem pbig (h : Grid p m a z) : 4 < p := Nat.lt_of_lt_of_le (by decide) h.block.primeSize

theorem axis (h : Grid p m a z) (t : ℕ) :
    z^t ≤ p^(Scale.len p m t * a) ∧ p^(Scale.len p m t * a) ≤ z^(t+1) := by
  have hv := Scale.axis h.block t 1 a
  rw [Scale.Sized,Scale.root_eq,one_mul] at hv
  rw [h.root]
  exact hv

theorem dimensions (h : Grid p m a z) :
    z^Scale.H ≤ p^highRows p m a ∧ p^highRows p m a ≤ z^(Scale.H+3) ∧
    z^Scale.D ≤ p^lowRows p m a ∧ p^lowRows p m a ≤ z^(Scale.D+2) ∧
    z^Scale.Y ≤ p^tailRows p m a ∧ p^tailRows p m a ≤ z^(Scale.Y+1) := by
  have hv := Scale.pref_band h.block 1 a
  dsimp only at hv
  rw [Scale.root_eq,one_mul] at hv
  rw [h.root]
  exact hv

theorem per_axis (h : Grid p m a z) {t : ℕ} (ht : t ≤ Scale.precision) :
    Scale.len p m t ≤ m := by
  apply (Nat.clog_le_iff_le_pow (show 1 < p by have := h.pbig;omega)).mpr
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) ht).trans h.minP) _

theorem rows (h : Grid p m a z) :
    directRows p m a ≤ m*a ∧ initialRows p m a ≤ 5*(m*a) ∧ tailRows p m a ≤ m*a := by
  have hs := h.per_axis (t:=Scale.S) (by decide)
  have hh := h.per_axis (t:=Scale.Head) (by decide)
  have he := h.per_axis (t:=Scale.End) (by decide)
  have ht := h.per_axis (t:=Scale.Tag) (by decide)
  have hr := h.per_axis (t:=Scale.Rest) (by decide)
  have hy := h.per_axis (t:=Scale.Y) (by decide)
  refine ⟨Nat.mul_le_mul_right _ hs,?_,Nat.mul_le_mul_right _ hy⟩
  unfold initialRows highRows lowRows Scale.prefixRows Scale.bandRows
  rw [←Nat.add_mul,←mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem prefix_range (h : Grid p m a z) :
    z^15168000 ≤ p^initialRows p m a ∧ p^initialRows p m a ≤ z^15168005 := by
  obtain ⟨a1,a2,b1,b2,_⟩ := h.dimensions
  rw [initialRows,pow_add]
  have hl := Nat.mul_le_mul a1 b1
  have hu := Nat.mul_le_mul a2 b2
  rw [←pow_add z, show Scale.H + Scale.D = 15168000 by decide] at hl
  rw [←pow_add z, show Scale.H + 3 + (Scale.D+2) = 15168005 by decide] at hu
  exact ⟨hl,hu⟩

theorem direct_range (h : Grid p m a z) :
    2^bitsPer p m a ≤ p^directRows p m a ∧ p^directRows p m a ≤ z^2763201 := by
  have hh := (h.axis Scale.S).2
  rw [show Scale.S+1 = 2763201 by decide] at hh
  refine ⟨?_,hh⟩
  rw [bitsPer,ell,Nat.mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by have := h.pbig;omega)) _

theorem block_length (h : Grid p m a z) : bitsPer p m a ≤ m*a*2763201 := by
  have hu := h.direct_range.1.trans h.direct_range.2
  rw [h.root,←pow_mul] at hu
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hu

theorem p_le (h : Grid p m a z) : p ≤ z := by
  rw [h.root]
  exact h.block.range.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_right _ (by have := h.copies;omega)))

theorem zbig (h : Grid p m a z) : 100000000 ≤ z := by
  have he : 2^27 ≤ z := (Nat.pow_le_pow_right (by decide)
    (by decide : 27 ≤ Scale.precision)).trans (h.minP.trans h.p_le)
  exact Nat.le_trans (by decide) he

theorem pos (h : Grid p m a z) : 0 < z := Nat.lt_of_lt_of_le (by decide) h.zbig

theorem large (h : Grid p m a z) : 2 ≤ z := Nat.le_trans (by decide) h.zbig

theorem floor_size (h : Grid p m a z) : m*a < z := by
  rw [h.root]
  exact Nat.lt_pow_self (by decide)

theorem initial_eights (h : Grid p m a z) : 8^initialRows p m a ≤ z^15 := by
  rw [show 8=(2:ℕ)^3 by decide,←pow_mul,h.root,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := h.rows.2.1;omega)

theorem tail_eights (h : Grid p m a z) {v : ℕ} (hv : v ≤ tailRows p m a) :
    8^v ≤ z^3 := by
  rw [show 8=(2:ℕ)^3 by decide,←pow_mul,h.root,←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := h.rows.2.2;omega)

theorem rank_floor (h : Grid p m a z) : p^rankOrder ≤ cap z := by
  unfold cap
  rw [h.root,←pow_mul]
  have hh := Nat.pow_le_pow_left h.block.range rankOrder
  rw [←pow_mul] at hh
  refine hh.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((by decide : rankOrder ≤ 58 * 832001).trans
    (Nat.mul_le_mul_right _ h.copies))

theorem bucket_cap (h : Grid p m a z) : p^rankOrder + cap z ≤ z^832002 := by
  exact (Nat.add_le_add_right h.rank_floor _).trans (by
    rw [←two_mul,cap,show 832002 = 832001+1 by decide,pow_succ' z 832001]
    exact Nat.mul_le_mul_right _ h.large)

end Grid
end Word3.Probe.Axes
