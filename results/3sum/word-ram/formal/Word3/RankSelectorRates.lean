import Word3.RankSelectorClock

/-! Price accounting through the actual masks, scatters and sweeps.
All cardinalities for frame and column construction remain explicit. -/
set_option autoImplicit false
namespace Word3.Rank.Deploy.Job
open Word3.Ram CellRam
variable {X : Type} {p k : ℕ} [hp : Fact p.Prime]

def count (J : X → Job p k) (x : X) := (J x).n

structure Rates (J : X → Job p k) (v : X → ℕ) : Prop where
  valid : ∀ x, (J x).Valid
  dim : Tiny (count J) (fun x => (J x).dim)
  high : Tiny (count J) (fun x => (J x).h)
  middle : Tiny (count J) (fun x => (J x).l)
  tail : Tiny (count J) (fun x => (J x).t)
  cells : ∀ x, (J x).n*p^(J x).h ≤ v x
  label : ∀ x, (J x).power ≤ v x
  raw : Clock (count J) v (fun x => Raw.statedTime p (J x).b (J x).κ (2*k) (J x).n)

namespace Rates
variable {J : X → Job p k} {v e : X → ℕ} (R : Rates J v)
include R

theorem entries : Clock (count J) v (fun x => (J x).n*p^(J x).h) :=
  Clock.below _ (fun x => (R.cells x).trans (Nat.le_succ _))

theorem length : Clock (count J) v (count J) := by
  apply R.entries.of_le
  exact fun x => Nat.le_mul_of_pos_right _ (Nat.pow_pos hp.out.pos)

theorem all : Clock (count J) v (fun x => (J x).total) :=
  (R.length.left 3).of_le (fun x => (J x).size_rows (R.valid x))

theorem span : Clock (count J) v (fun x => (J x).span) := by
  apply (((R.length.left 3).extra (128+k)).add (R.all.left 4)).of_le
  intro x
  change (J x).M - header k ≤ 3*(J x).n+(128+k)+4*(J x).total
  have h : (J x).M = 128+k+3*(J x).n+4*(J x).total := rfl
  omega

theorem mirror : Clock (count J) v (fun x => (J x).mirrorTime) :=
  (R.span.num 139).extra 107

theorem types : Clock (count J) v (fun x => (J x).typePrice) :=
  (R.all.num ((k+k)*121+145)).extra 90

theorem mask : Clock (count J) v (fun x => (J x).maskPrice) := by
  have h : Clock (count J) v (fun x => (J x).x.a + (J x).x.b) :=
    R.all.of_le (fun _ => Nat.le_add_right _ _)
  exact (h.num 109).extra 181

theorem column : Clock (count J) v (fun x => (J x).columnTime (J x).h) := by
  apply (((R.entries.num 105).add (R.length.num 130)).extra 192).of_le
  intro x
  have h : (J x).targets ≤ (J x).n :=
    (primaries_length _).trans (R.valid x).admissible.lengthC
  exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ h).trans_eq
    (by rw [Nat.mul_add,←Nat.mul_assoc];rfl)) _

theorem frame (emit : Clock (count J) v e) :
    Clock (count J) v (fun x => (J x).framePrice (e x)) := by
  have col : Clock (count J) v (fun x => (J x).columnPrice (J x).h (e x)) :=
    ((R.mask.add emit).add R.column).extra 3
  have read : Clock (count J) v (fun x => CellRam.ticks p k ((J x).n*p^(J x).h)) :=
    (R.entries.num (CellRam.rate p k)).extra 105
  exact ((R.types.add (col.left (stride p k))).add read).extra 39

theorem weighted (emit : Clock (count J) v e) :
    Clock (count J) v (fun x => (J x).priceC (e x)) := by
  have prep : Clock (count J) v (fun x => (J x).prepareTime) :=
    (R.mirror.add (R.all.num 54)).extra 74
  have startup : Clock (count J) v (fun x => (J x).startup) :=
    ((Clock.tiny v (R.high.add (Tiny.const (count J) (k+k)))).num 37).extra 610
  have action : Clock (count J) v (fun x => (J x).frameStepPrice (e x)) :=
    ((R.frame emit).extra ((k+k)*85)).extra 148
  have acc : Clock (count J) v (fun x => (J x).accumulatedPrice (e x)) :=
    ((startup.add (action.by_left (R.dim.pow (k+k)))).add R.mirror).extra 39
  exact ((prep.add (R.all.num 139)).add acc).extra 179

end Rates
end Word3.Rank.Deploy.Job
