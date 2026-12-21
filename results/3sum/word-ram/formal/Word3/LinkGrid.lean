import Word3.LinkShield
import Word3.ProbeResident

/-! Event, address and source-score identities at the common integral
scale. The selected shift family is Shifts.scan from the ordered source. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

namespace Task
variable {x : Task p m W} {D : Device} {y : Store} {q i : ℕ}

def checksFor (x : Task p m W) (b : Orbit.Fixed p (25*m)) :=
  checks b (candidate b x.a) x.J.D (split p m x.a) rankOrder x.v

def reportValue (x : Task p m W) (b : Orbit.Fixed p (25*m)) : Bool → ℕ
  | false => (x.checksFor b).second.before
  | true => (x.checksFor b).second.value x.sel

theorem reports (x : Task p m W) (b : Orbit.Fixed p (25*m)) (next : Bool) :
    (x.table b next).value = x.reportValue b next := by
  cases next
  · exact (screen_before b (candidate b x.a) x.J.D (split p m x.a) rankOrder x.v
      (rightAt p m x.a) (leftAt p m x.a x.v)).symm
  · exact (screen_value b (candidate b x.a) x.J.D (split p m x.a) rankOrder x.v
      (rightAt p m x.a) (leftAt p m x.a (x.v+1)) x.sel).symm

variable {z : ℕ} {next : Bool}

theorem intensity (grid : Grid p m x.a z) (valid : Axes.Ready b)
    (input : Axes.Input x.J.D z) (size : x.length next ≤ tailRows p m x.a) :
    (x.table b next).tally ≤ z^29369407 :=
  all_count_bound grid valid _ (bounded x.J.D grid input (x.result b next)) size

theorem space (grid : Grid p m x.a z) (valid : Axes.Ready b)
    (input : Axes.Input x.J.D z) (size : x.length next ≤ tailRows p m x.a)
    (base : ℕ) :
    Host.Placed (x.table b next) (positive_batches valid.certified)
      base (base + z^26604804) := by
  intro j hj i _
  let q := x.table b next
  let s := q.atOrdinal (positive_batches valid.certified) hj i
  refine (s.span_bound base).trans (Nat.add_le_add_left ?_ _)
  have len : Lengths (projected x.J.D (Axes.base p m x.a x.J.D) (x.result b next)) z :=
    (bounded x.J.D grid input (x.result b next)).toLengths
  apply le_trans _ (grid.peak_width _ size len)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (tickets_max b (candidate b x.a) s.g s.t s.L) _)

end Task
end Word3.Probe.Link.Launch
