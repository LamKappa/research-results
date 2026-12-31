import RP.SF165.Supply.Bands

/-! All constants are fixed before seeing the input. The augmented
branch recomputes the geometric parameters at four times the capacity.
It does not change the public levels or the common cutoff. -/
namespace R65.Supply
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos pack_one width_size prec prec_pos prec_eq prec_le prec_small
open R65.Supply.Net
open Sale.Bucket
open scoped Classical

def radius (_ : Unit := ()) : ℚ := 8*Grades.inv/Cfg.ε
def window (_ : Unit := ()) : ℚ := 2*radius+2*Grades.reach
def rangePrice (_ : Unit := ()) : ℚ := window+(Grades.reach:ℚ)
theorem radius_pos : 0 < radius := by
  have hi : 0 < (Grades.inv:ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have he := Cfg.ε_pos
  unfold radius;positivity
theorem wide : 0 < window := by
  unfold window
  have := radius_pos
  positivity
theorem range_pos : 0 < rangePrice := add_pos_of_pos_of_nonneg wide (Nat.cast_nonneg _)
theorem inside_window : radius ≤ window := by
  rw [window]
  linarith only [radius_pos,Nat.cast_nonneg (α:=ℚ) Grades.reach]
theorem units_time : (Cfg.ε/8)*radius=Grades.inv := by
  have he := Cfg.ε_pos
  unfold radius
  field_simp

structure Setup where
  n : ℕ
  b : ℕ
  C : Dial
  Ω : ℕ
  reach : (Grades.reach:ℚ) ≤ C.lamp.M
  ok : Sized C.lamp n Ω (frac C)

namespace Setup
def factorD (N : ℕ) := (2+8*(N:ℚ))/prec
theorem factorD_one (N : ℕ) : 1 ≤ factorD N := by
  rw [factorD,le_div_iff₀ eps_strict]
  linarith only [show prec ≤ 1 from prec_small,Nat.cast_nonneg (α:=ℚ) N]

def enoughRoots (n : ℕ) (l : Gauge) :=
  1+⌈4*l.D*l.spread*((n:ℚ)+1)⌉₊+⌈zoneCount l*2*((n:ℚ)+1)/prec⌉₊

theorem expense_paid (n : ℕ) (l : Gauge) :
    zoneCount l*2*((n:ℚ)+1) ≤ prec*enoughRoots n l := by
  rw [←div_le_iff₀' eps_strict]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))

theorem raw_paid (n : ℕ) (l : Gauge) :
    4*l.D*l.spread*((n:ℚ)+1) ≤ enoughRoots n l :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))

theorem enough_one (n : ℕ) (l : Gauge) : 1 ≤ enoughRoots n l :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem sized (n : ℕ) (C : Dial)
    (he : 2+8*(C.lamp.N:ℚ) ≤ C.lamp.D*prec) :
    Sized C.lamp n (enoughRoots n C.lamp) (frac C) := by
  have hi : C.lamp.D*C.lamp.walk ≤ 1*gap C := by rw [one_mul];exact C.enters
  have hf := multiply C C.redirect
  refine ⟨⟨⟨C.lamp.dist.le,C.lamp.stretch,C.lamp.count,he,(frac_bounds _).1,
    multiply C hi,?_⟩,enough_one ..,C.lamp.spread_pos,?_,raw_paid ..⟩,expense_paid ..⟩
  · change C.lamp.walk*((C.lamp.N:ℚ)+1)*(2*frac C) ≤ prec
    rw [←mul_assoc];exact hf
  omega


def cap (a : Setup) := a.Ω^a.C.lamp.N
def jobs (a : Setup) := 4*(a.n+a.cap*Grades.width)
def direct (n b : ℕ) (r : ℚ) (hr : (Grades.reach:ℚ) ≤ r) : Setup :=
  let N := shifts
  let l : Gauge := ⟨r,factorD N,N,lt_of_lt_of_le
     (Nat.cast_pos.mpr (Nat.succ_pos _)) hr,factorD_one _,shifts_Q.ge⟩
  let C := toDial l
  {n:=n,b:=b,C:=C,Ω:=enoughRoots n C.lamp,reach:=hr,
   ok:=sized n C (by
      change 2+8*(N:ℚ) ≤ factorD N*prec
      rw [factorD,div_mul_cancel₀ _ eps_strict.ne']) }

theorem outer (a : Setup) {j : ℕ} (hj : j<Grades.visits) :
    (Grades.limitAt (Grades.indexAt j):ℚ) ≤ a.C.lamp.M :=
  (Nat.cast_le.mpr ((Grades.maximum_bound _ hj).trans (Nat.le_succ _))).trans a.reach


end Setup

def parameters (n : ℕ) := Setup.direct n (Grades.groups n) rangePrice
  (le_add_of_nonneg_left wide.le)
def widthOf (relay : Bool) := if relay then 4*Grades.seats else Grades.seats
def settings (relay : Bool) := parameters (widthOf relay)
def rootCap (relay : Bool) := if relay then Grades.seats else Grades.roots Grades.seats

theorem diameter (relay : Bool) : (settings relay).C.lamp.M = rangePrice := rfl
theorem space (relay : Bool) : (settings relay).n = widthOf relay := rfl
theorem firms (relay : Bool) : (settings relay).b = Grades.groups (widthOf relay) := rfl

theorem enough (n : ℕ) : n ≤ Grades.groups n := by
  have hn : n ≤ Grades.length n :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ Grades.positive)
  exact hn.trans (Nat.le_self_pow (by exact Nat.succ_ne_zero _) _)

theorem range_space : 2*Grades.seats ≤ (settings true).n := by
  rw [space, widthOf, ite_eq_left rfl]
  exact Nat.mul_le_mul_right _ (by decide)

theorem range_firms : 2*Grades.seats ≤ (settings true).b := by
  rw [firms]
  exact range_space.trans (enough _)

end
end R65.Supply
