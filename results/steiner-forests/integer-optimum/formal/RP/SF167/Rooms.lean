import RP.SF167.AllRoots
import RP.SF167.DistanceFilter
namespace R67
open Finset Net Parcel Parcel.Bucket
noncomputable section
open scoped Classical

/-- Public choices for every sheet and every arm. -/
structure Setup where
  n : ℕ
  b : ℕ
  C : Dial
  Ω : ℕ
  reach : (Sweep.reach:ℚ) ≤ C.lamp.M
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
def jobs (a : Setup) := 4*(a.n+a.cap*Sweep.width)
def direct (n b : ℕ) (r : ℚ) (hr : (Sweep.reach:ℚ) ≤ r) : Setup :=
  let N := shifts
  let l : Gauge := ⟨r,factorD N,N,lt_of_lt_of_le
     (Nat.cast_pos.mpr (Nat.succ_pos _)) hr,factorD_one _,shifts_Q.ge⟩
  let C := toDial l
  {n:=n,b:=b,C:=C,Ω:=enoughRoots n C.lamp,reach:=hr,
   ok:=sized n C (by
      change 2+8*(N:ℚ) ≤ factorD N*prec
      rw [factorD,div_mul_cancel₀ _ eps_strict.ne']) }

theorem outer (a : Setup) {j : ℕ} (hj : j<Sweep.visits) :
    (Sweep.limitAt (Sweep.indexAt j):ℚ) ≤ a.C.lamp.M :=
  (Nat.cast_le.mpr ((Sweep.maximum_bound _ hj).trans (Nat.le_succ _))).trans a.reach

theorem rows_ok (a : Setup) {V E D : Type} [Nonempty V]
    {g : Net V E D} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E]
    [DecidableEq D] [Fintype D] {f : Mask D → Pouch D}
    {A : Finset D} {L : Finset (Mask D)} {y u : Prices D} {T : ℚ} {v : Finset (Mask D) → ℚ}
    (source : Net.Source g f A L y a.C.lamp.M T)
    (hA : A.card ≤ a.n) (he : source.Earns u v) :
    OfferRow g f u (checked g f y a.C) A L a.cap a.jobs v :=
  source.row a.ok.cut hA he (fun _ _ h => Net.Folded.print h a.ok)

end Setup
end
end R67
