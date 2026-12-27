import Candidate.Offline2087.RBridge
import Candidate.Offline2087.Columns

namespace Offline2087.Completion
open Price

/-- Sum successive changes in the table. The j-th change is multiplied
by the fraction of the j-th subinterval to the left of x. -/
def steps (f : Nat → Nat) (x : R) : Nat → R
  | 0 => embed (f 0)
  | i+1 => steps f x i + embed ((f (i+1):Rat) - f i) *
      min (embed 1) (max (embed 0) (embed 30 * x - embed i))

def curve (f : Nat → Nat) (x : R) := steps f x 30 * embed (-1/10000000000)
def stairs (f : Nat → Nat) (x : Rat) : Nat → Rat
  | 0 => f 0
  | i+1 => stairs f x i + ((f (i+1):Rat)-f i)*min 1 (max 0 (30*x-i))

theorem ramp (f : Nat → Nat) (a : Location) (i : Nat) :
    stairs f a.value i = if i≤a.idx then (f i:Rat) else linear f a.idx a.off := by
  induction i with
  | zero => simp [stairs]
  | succ i ih =>
    rw [stairs,ih]
    have p := a.nn
    have q := a.hi
    have eq : 30*a.value=(a.idx:Rat)+a.off := by unfold Location.value;grind
    rw [eq]
    by_cases u : i<a.idx
    · have z := Rat.natCast_le_natCast.mpr (show i+1≤a.idx by omega)
      rw [Rat.natCast_add,Rat.natCast_ofNat] at z
      rw [ite_eq_left (by omega),ite_eq_left (by omega),
        show min 1 (max 0 ((a.idx:Rat)+a.off-i))=1 by grind]
      grind
    · by_cases v : i=a.idx
      · rw [ite_eq_left (by omega),ite_eq_right (by omega),v]
        unfold linear
        rw [show min 1 (max 0 ((a.idx:Rat)+a.off-a.idx))=a.off by grind]
        grind
      · have z := Rat.natCast_le_natCast.mpr (show a.idx+1≤i by omega)
        rw [Rat.natCast_add,Rat.natCast_ofNat] at z
        rw [ite_eq_right (by omega),ite_eq_right (by omega),
          show min 1 (max 0 ((a.idx:Rat)+a.off-i))=0 by grind]
        grind

theorem steps_follow {x : R} {s : Nat → Rat} (v : Tracks s x) (f : Nat → Nat) (i : Nat) :
    Tracks (fun n => stairs f (s n) i) (steps f x i) := by
  induction i with
  | zero => exact fixed _
  | succ i ih =>
    exact ih.add ((fixed ((f (i+1):Rat) - f i)).mul
      ((fixed 1).minimum ((fixed 0).maximum (((fixed 30).mul v).sub (fixed i)))))

theorem continuous_curve {x : R} {s : Nat → Location}
    (v : Tracks (fun n => (s n).value) x) (f : Nat → Nat) :
    Tracks (fun n => -linear f (s n).idx (s n).off/10000000000) (curve f x) := by
  apply ((steps_follow v f 30).mul (fixed (-1/10000000000))).congr
  intro n
  rw [ramp,ite_eq_right (Nat.not_le.mpr (s n).lt)]
  grind

theorem on_grid {x : R} (h : unit x) :
    ∃ s : Nat → Location, Tracks (fun n => (s n).value) x := by
  obtain ⟨u,r,p⟩ := in_unit h
  have w (n : Nat) := Price.location (u n) (p n).1 (p n).2
  exact ⟨fun n => Classical.choose (w n),r.congr (fun n => (Classical.choose_spec (w n)).symm)⟩

/-- (7), first line, on the Cauchy completion of the rationals. -/
theorem first_line {j : Nat} (hj : j<3) (x y : R) (hx : unit x) (hy : unit y) :
    curve (E j) x ≤ embed 0 ∧ curve (L j) y ≤ embed 0 ∧ embed (taxAt j) ≤ embed 0 ∧
    max x y * curve (E j) x + (embed 1 - min x y) * curve (L j) y ≤ embed (taxAt j) := by
  obtain ⟨X,u⟩ := on_grid hx
  obtain ⟨Y,v⟩ := on_grid hy
  have a := continuous_curve (s:=X) u (E j)
  have b := continuous_curve (s:=Y) v (L j)
  have w (n : Nat) := charge_column j hj (X n) (Y n)
  exact ⟨a.le (fixed 0) (fun n => (w n).1),b.le (fixed 0) (fun n => (w n).2.1),
    (reflects ..).mpr (w 0).2.2.1,(((u.maximum v).mul a).add
      (((fixed 1).sub (u.minimum v)).mul b)).le (fixed _) (fun n => (w n).2.2.2)⟩
end Offline2087.Completion
