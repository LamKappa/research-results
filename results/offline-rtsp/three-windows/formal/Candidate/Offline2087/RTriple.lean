import Candidate.Offline2087.RInterpolation
import Candidate.Offline2087.JointPrices

namespace Offline2087.Completion
open Price
abbrev Triple := Nat → R
def ascending (X : Triple) :=
  embed 0≤X 0 ∧ X 0≤X 1 ∧ X 1≤X 2 ∧ X 2≤embed 1

def Presents (U : Nat → Column) (X : Triple) :=
  ∀ j : Nat, j<3 → Tracks (fun n => values (U n) j) (X j)

theorem realize {X : Triple} (h : ascending X) :
    ∃ U, (∀ n, ordered (U n)) ∧ Presents U X := by
  obtain ⟨a,b,c,t,u,v,bdd⟩ := ordered_reps h.1 h.2.1 h.2.2.1 h.2.2.2
  let w (n j : Nat) := if j=0 then a n else if j=1 then b n else c n
  have ok (n j : Nat) : ∃ x : Location, x.value=w n j := by
    have := bdd n
    apply Price.location <;> unfold w <;> split <;> grind
  let U : Nat → Column := fun n j => Classical.choose (ok n j)
  have f (n j : Nat) : values (U n) j=w n j := Classical.choose_spec (ok n j)
  refine ⟨U,fun n => ?_,fun j hj => ?_⟩
  · unfold ordered
    simp only [f]
    exact ⟨(bdd n).2.1,(bdd n).2.2.1⟩
  · have k : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases k with rfl|rfl|rfl
    · exact t.congr (fun n => (f n 0).symm)
    · exact u.congr (fun n => (f n 1).symm)
    · exact v.congr (fun n => (f n 2).symm)

def sum (X : Triple) := X 0+X 1+X 2
def D (i : Nat) (X : Triple) := sum (fun j => curve (rate i j) (X j))

theorem sum_tracks {s : Nat → Vector3} {X : Triple}
    (e : ∀ j, j<3 → Tracks (fun n => s n j) (X j)) :
    Tracks (fun n => sum3 (s n)) (sum X) :=
  ((e 0 (by decide)).add (e 1 (by decide))).add (e 2 (by decide))

namespace Presents
variable {X Y : Triple} {U W : Nat → Column}
theorem prices (v : Presents U X) (i : Nat) :
    Tracks (fun n => dPrice i (U n)) (D i X) := by
  have j (k : Nat) (h : k<3) :=
    continuous_curve (s:=fun n => U n k) (v k h) (rate i k)
  apply (((j 0 (by decide)).add (j 1 (by decide))).add (j 2 (by decide))).congr
  intro n
  unfold dPrice sum3
  grind

open Tail (p q g)
def F (k j : Nat) (s : R) := if k≤j then embed 1-s else embed 1
def Rk (k : Nat) (X : Triple) :=
  F k 0 (embed q*X 0) * F k 1 (embed q*X 1) *
  F k 2 (embed q*X 2 + embed p*X 0)
def early (i : Nat) (X Y : Triple) :=
  sum (fun j => if j<i then embed 0 else embed g * max (X j) (Y j))
def late (i : Nat) (X Y : Triple) :=
  sum (fun j => if j<i then embed g * max (X j) (Y j) else embed 0)
def take (i k j : Nat) (X : Triple) :=
  if j<i ∧ k≤j then Rk k X * X j else embed 0

/-- Each term under the maximum in (5). -/
def band (i k l : Nat) (X Y : Triple) :=
  early i X Y + embed g*sum (fun j => max (take i k j X) (take i l j Y)) -
   (embed 1+early i X Y-late i X Y)*(embed 2-Rk k X-Rk l Y)*embed (1/2)

theorem factor_track {x : R} {s : Nat → Rat} (w : Tracks s x) (k j : Nat) :
    Tracks (fun n => takeFactor k j (s n)) (F k j x) := by
  unfold takeFactor F
  by_cases h : k≤j
  · simp only [ite_eq_left h];exact (fixed 1).sub w
  · simp only [ite_eq_right h];exact fixed 1

theorem missed (v : Presents U X) (k : Nat) :
    Tracks (fun n => residual k (values (U n))) (Rk k X) := by
  have a (j : Nat) (h : j<3) := (fixed q).mul (v j h)
  exact ((factor_track (a 0 (by decide)) k 0).mul (factor_track (a 1 (by decide)) k 1)).mul
    (factor_track ((a 2 (by decide)).add ((fixed p).mul (v 0 (by decide)))) k 2)

theorem earns (v : Presents U X) (i k j : Nat) (h : j<3) :
    Tracks (fun n => award i k j (values (U n))) (take i k j X) := by
  unfold award take
  by_cases a : j<i ∧ k≤j
  · simp only [ite_eq_left a];exact (v.missed k).mul (v j h)
  · simp only [ite_eq_right a];exact fixed 0

theorem table (v : Presents U X) (w : Presents W Y) (i k l : Nat) :
    Tracks (fun n => quote i k l (values (U n)) (values (W n))) (band i k l X Y) := by
  have a (j : Nat) (h : j<3) := (fixed g).mul ((v j h).maximum (w j h))
  have b : Tracks (fun n => B i (values (U n)) (values (W n))) (early i X Y) := by
    unfold B early;apply sum_tracks;intro j h
    unfold earlyPiece
    by_cases p : j<i
    · simp only [ite_eq_left p];exact fixed 0
    · simp only [ite_eq_right p];exact a j h
  have c : Tracks (fun n => C i (values (U n)) (values (W n))) (late i X Y) := by
    unfold C late;apply sum_tracks;intro j h
    unfold latePiece
    by_cases p : j<i
    · simp only [ite_eq_left p];exact a j h
    · simp only [ite_eq_right p];exact fixed 0
  have d := sum_tracks
    (s:=fun n j => max (award i k j (values (U n))) (award i l j (values (W n))))
    (X:=fun j => max (take i k j X) (take i l j Y))
    (fun j h => (v.earns i k j h).maximum (w.earns i l j h))
  exact (b.add ((fixed g).mul d)).sub
    ((((fixed 1).add b).sub c).mul (((fixed 2).sub (v.missed k)).sub (w.missed l))).half
end Presents
end Offline2087.Completion
