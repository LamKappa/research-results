import Word3.LinkEmitter

/-! The chosen-level bound applies before testing the third score.
One charge is made for every returned record, whether or not the
acceptance checks succeed. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

variable {U : ℕ}

namespace Sheet
variable {x : Sheet p m W U} {D : Device} {mem : Store} {next : Bool}
variable {z : ℕ} {hb : Axes.Ready b}

def passed (x : Sheet p m W U) (b : Orbit.Fixed p (25*m)) : Bool → Prop
  | false => True
  | true => (x.task.checksFor b).second.Pass x.task.sel

def available (next : Bool) (x : Sheet p m W U) (b : Orbit.Fixed p (25*m)) :=
  (panel b next x).amount (below b next x)

def consumed (next : Bool) (x : Sheet p m W U) (b : Orbit.Fixed p (25*m)) :=
  (panel b next x).duration (below b next x) true

theorem pass_bound (grid : Grid p m x.task.a z) (valid : Axes.Ready b)
    (input : Axes.Input x.task.J.D z)
    (length : x.task.length next ≤ tailRows p m x.task.a) (cheap : x.passed b next) :
    available next x b ≤ z^29368018 ∧ consumed next x b ≤ z^29369406 := by
  have h : available next x b ≤ z^29368018 := by
    cases next
    · exact work_after _ grid valid input length
    · exact work_trial _ grid valid input length x.task.sel cheap
  exact ⟨h,paid grid valid _ (bounded x.task.J.D grid input (x.task.result b next)) length h⟩

def initial (x : Sheet p m W U) := (x.task.J.n+2)^(2*U+16)

theorem credit (fit : z^(Scale.reserve-1) ≤ x.task.J.n)
    (sum : available next x b ≤ z^29368018)
    (grid : Grid p m x.task.a z) :
    x.initial + x.cost * available next x b ≤ (x.task.J.n+2)^(2*U+17) := by
  have transfer {z n q r : ℕ} (hz : 0 < z) (h : z^r ≤ n) (hr : q ≤ r*2) :
      z^q ≤ (n+2)^2 := by
    have e := Nat.pow_le_pow_right hz hr
    rw [pow_mul] at e
    exact e.trans (Nat.pow_le_pow_left (h.trans (Nat.le_add_right _ 2)) 2)
  have n : available next x b ≤ (x.task.J.n+2)^2 :=
    sum.trans (transfer grid.pos fit (by decide))
  have e := times_bound (le_rfl : x.cost ≤ (x.task.J.n+2)^(U+U)) n
  exact plus_two (size_two _) le_rfl (e.trans (raised (size_two _) (by omega)))

end Sheet
end Word3.Probe.Link.Launch
