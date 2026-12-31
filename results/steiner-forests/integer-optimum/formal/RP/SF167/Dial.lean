import RP.SF167.FullSum
namespace R67.Parcel.Bucket
noncomputable section
open Finset Net
open scoped Classical
variable {V : Type} [DecidableEq V] {S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : V} {p : V → ℚ}
    {j : V → ℕ} {D₀ k m n : ℕ}


@[irreducible] def shifts (_ : Unit := ()) : ℕ := 100*Sweep.visits*Sweep.width
theorem shifts_pos : 0 < shifts := by
  unfold shifts
  exact Nat.mul_pos (Nat.mul_pos (by decide) Sweep.positive) Sweep.width_pos
theorem shifts_Q : (shifts:ℚ)*prec=1 := by
  unfold shifts
  push_cast
  change 100*(Sweep.visits:ℚ)*packSize*prec=1
  rw [show 100*(Sweep.visits:ℚ)*packSize*prec=Sweep.visits*(100*prec*packSize) by ring,prec_eq,Sweep.sweep_mass]
theorem eps_strict : 0 < prec := prec_pos

/-- Keep the two large finite state counts as fields when reconstructing the path.
No table expansion is required in an equality between actions. -/
structure Slots (a : Gauge) (v : ℚ) where
  size : ℕ
  len : ℕ
  count : v^(2*shifts+1)*a.density ≤ (size:ℚ)
  ready : 2*a.radius*(v^(2*shifts+1))/prec ≤ (len:ℚ)

def fill (a : Gauge) (v : ℚ) : Slots a v where
  size := ⌈v^(2*shifts+1)*a.density⌉₊
  len := ⌈2*a.radius*(v^(2*shifts+1))/prec⌉₊
  count := Nat.le_ceil _
  ready := Nat.le_ceil _

/-- All geometric and price scales are independent of the input size. -/
structure Dial where
  lamp : Gauge
  gap : ℚ
  sizes : Slots lamp gap
  separation : 10 ≤ gap
  next : 16*lamp.radius ≤ prec*gap
  reserve : 88*packSize*lamp.error ≤ prec*gap
  enters : lamp.D*lamp.walk ≤ gap
  redirect : lamp.walk*((lamp.N:ℚ)+1)*2 ≤ prec*gap

def gap (C : Dial) := C.gap
theorem gap_parts (C : Dial) : 2 ≤ gap C ∧ 10 ≤ gap C :=
  ⟨le_trans (by norm_num) C.separation,C.separation⟩
theorem gap_big (C : Dial) : 1 ≤ gap C := le_trans (by norm_num) C.separation
theorem gap_pos (C : Dial) : 0 < gap C := zero_lt_one.trans_le (gap_big _)
def frac (C : Dial) : ℚ := 1/gap C
theorem frac_bounds (C : Dial) : 0 < frac C ∧ frac C ≤ 1/2 :=
  ⟨one_div_pos.mpr (gap_pos _),one_div_le_one_div_of_le (by norm_num) (gap_parts _).1⟩
theorem frac_times (C : Dial) {x y : ℚ} (h : gap C*x ≤ y) : x ≤ frac C*y := by
  rw [frac,one_div,inv_mul_eq_div]
  exact (le_div_iff₀' (gap_pos _)).mpr h

theorem multiply (C : Dial) {x y : ℚ} (h : x ≤ y*gap C) : x*frac C ≤ y := by
  rw [frac,one_div,←div_eq_mul_inv]
  exact (div_le_iff₀ (gap_pos _)).mpr h

def toDial (a : Gauge) : Dial where
  lamp := a
  gap := 10+16*a.radius/prec+88*packSize*a.error/prec+a.D*a.walk+a.walk*((a.N:ℚ)+1)*2/prec
  sizes := fill _ _
  separation := by
    have := a.D_pos;have := a.walk_pos;have := a.radius_pos;have := a.error_pos;have := eps_strict;have := pack_pos
    exact le_trans (le_trans (le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity)))
      (le_add_of_nonneg_right (by positivity))
  next := by
    have := a.D_pos;have := a.walk_pos;have := a.error_pos;have := eps_strict;have := pack_pos
    exact (div_le_iff₀' eps_strict).mp <| le_trans
      ((le_add_of_nonneg_left (by norm_num : (0:ℚ)≤10)).trans (le_add_of_nonneg_right (by positivity)))
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  reserve := by
    have := a.D_pos;have := a.walk_pos;have := a.radius_pos;have := eps_strict;have := pack_pos
    exact (div_le_iff₀' eps_strict).mp ((le_add_of_nonneg_left (by positivity)).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))))
  enters := by
    have := a.radius_pos;have := a.walk_pos;have := a.error_pos;have := eps_strict;have := pack_pos
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  redirect := by
    have := a.D_pos;have := a.walk_pos;have := a.radius_pos;have := a.error_pos;have := eps_strict;have := pack_pos
    exact (div_le_iff₀' eps_strict).mp (le_add_of_nonneg_left (by positivity))

end
end R67.Parcel.Bucket
