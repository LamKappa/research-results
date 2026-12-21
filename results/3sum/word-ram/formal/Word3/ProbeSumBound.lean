import Word3.ProbeReady
import Word3.ShiftOrder

/-! The tight inverse-moment term is bounded without rounding real
logarithms. The estimates use only the actual selected shift map. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
namespace Word3.Probe.Axes
open Orbit Orbit.Shifts

variable {p m a z : ℕ}

theorem direct_factor (h : Grid p m a z) :
    (3/2:ℝ)^bitsPer p m a ≤ (z:ℝ)^1616500 := by
  have hi : (3/2:ℝ)^200 ≤ 2^117 := by
    rw [div_pow,div_le_iff₀ (by positivity)]
    exact_mod_cast (show (3:ℕ)^200 ≤ 2^117*2^200 by decide +kernel)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 200 ≠ 0)).mp
  rw [←pow_mul (3/2:ℝ), Nat.mul_comm (bitsPer p m a) 200, pow_mul (3/2:ℝ) 200,
    ←pow_mul (z:ℝ)]
  apply (pow_le_pow_left₀ (by positivity) hi _).trans
  rw [h.root,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,←pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by have ht := h.block_length;omega)

theorem direct_three (h : Grid p m a z) :
    (3:ℝ)^bitsPer p m a ≤ (z:ℝ)^4379701 := by
  have hh := real_times (by positivity) (direct_factor h) (cast_bound h.ell_pow)
  rw [Nat.cast_pow,Nat.cast_ofNat,show 1616500+2763201=4379701 by decide] at hh
  change _ * (2:ℝ)^bitsPer p m a ≤ _ at hh
  rw [←mul_pow,show (3/2:ℝ) * 2=3 by norm_num] at hh
  exact hh

theorem scale_two (h : Grid p m a z) : (2:ℝ) ≤ (z:ℝ)^1 := by
  rw [pow_one]
  exact_mod_cast h.large

variable [Fact p.Prime] {b : Fixed p (25*m)}

abbrev Matrix (p m a : ℕ) := Rows (Fin a) (bitsPer p m a) (25*m)

def candidate (b : Fixed p (25*m)) (a : ℕ) : Matrix p m a :=
  Shifts.scan b.design a (bitsPer p m a) 0

omit [Fact p.Prime] in
theorem candidate_ok (b : Fixed p (25*m)) (a : ℕ) :
    Simultaneous b.design (candidate b a) := Shifts.scan_bound _ _ _

abbrev copiesOf (b : Fixed p (25*m)) (a : ℕ) :=
  Pass b (Fin a) (directRows p m a)

def bucket (p z : ℕ) := p^rankOrder+cap z

def matchFactor (p m a z : ℕ) [NeZero p] :=
  matchBudget p (directRows p m a) (Groups (25*m)) (Fin a)
      (TagSpace p (25*m)) (DirectEnd p (25*m)) (bucket p z)

theorem inverse_cost (h : Grid p m a z) (hb : Ready b) :
    (matchFactor p m a z:ℝ) * (Fintype.card (copiesOf b a) *
      (2 * ((3/2:ℝ)^bitsPer p m a * moment (1/2) b.design ^ a))) ≤ (z:ℝ)^29369400 := by
  have nz := (Nat.cast_pos (α:=ℝ)).mpr h.pos
  have hlo : (matchFactor p m a z:ℝ) ≤ (z:ℝ)^31016808 := cast_bound h.match_size
  have hw := cast_bound (pass_grid h hb)
  have hh := real_times (by have ht := moment_positive b.design (1/2) (by norm_num); positivity) (direct_factor h) ((inverse_grid h hb).trans_eq (pow_one (z:ℝ)).symm)
  have hx := real_times (by have ht := moment_positive b.design (1/2) (by norm_num); positivity)
    (scale_two h) hh
  have ha := real_times (by have ht := moment_positive b.design (1/2) (by norm_num); positivity) hw hx
  have hs := real_times (by have ht := moment_positive b.design (1/2) (by norm_num); positivity) hlo ha
  apply (mul_le_mul_iff_left₀ (pow_pos nz 4247200)).mp
  rw [←pow_add (z:ℝ) 29369400]
  refine le_trans (le_trans (le_of_eq ?_) hs) (pow_le_pow_right₀ ?_ ?_)
  · simp only [mul_assoc]
  · exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) h.large)
  · decide

theorem forward_cost (h : Grid p m a z) (hb : Ready b) {n : ℕ} (hn : n ≤ z^Scale.reserve) :
    (n:ℝ) * (Fintype.card (copiesOf b a) *
      (2 * ((3:ℝ)^bitsPer p m a * moment 2 b.design ^ a))) ≤ (z:ℝ)^29369400 := by
  have ht := moment_positive b.design 2 (by norm_num)
  have hh := real_times (by positivity) (direct_three h) (forward_grid h hb)
  have hx := real_times (by positivity) (scale_two h) hh
  have ha := real_times (by positivity) (cast_bound (pass_grid h hb)) hx
  have hs := real_times (by positivity) (cast_bound hn) ha
  exact hs.trans (pow_le_pow_right₀ (by exact_mod_cast (Nat.le_trans
    (by decide : 1 ≤ 2) h.large)) (by decide))

end Word3.Probe.Axes
