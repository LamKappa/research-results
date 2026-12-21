import Word3.LinkStageInterface
import Word3.BatchLoop

/-! When no tail row has yet been applied, the stored dense output
already supplies all requested weighted cells of the shorter plan.
Its physical row stride stays p^H, even for an empty prefix. -/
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
variable {κ k : ℕ} {T : Routes.Kit κ p m k}

namespace Stage
variable {x : Stage T W U} {D : Device} {mem : Store} {Y : Type}
  {E : Context Y} {π : Y → Stage T W U} {a f : Y → ℕ}
variable {base : ℕ}

def Written (x : Stage T W U) (base : ℕ) (mem : Store) :=
  ∀ c ∈ x.dense.data.target, ∀ g f,
    mem (base+x.dense.location c g f) = x.dense.result (c,g,f)

theorem from_stored (h : x.dense.stored base 0 mem) : x.Written base mem :=
  fun _ hc => x.dense.assigned h hc

private theorem zero_t {a h l t n z : ℕ} (grid : Grid p m a z)
    (X : Rank.Data ℤ p n) (P : Rank.Plan p n h (l+t))
    (hh : h ≤ highRows p m a) (hl : l ≤ lowRows p m a)
    (fa fb : ℤ → ℤ) (s : Serial p b)
    (seed : Buffer ℤ p (directRows p m a) (Fin a) (HeaderSpace p (25*m)) (SourceEnd p (25*m)))
    (init : Seeded b (candidate b a) (Pad.labels X P hh hl) fa fb s
      (Nat.le_of_lt_succ (selected p m a t).isLt) seed)
    (valid : Axes.Ready b) (zero : t=0)
    (c : ℤ) (hc : c ∈ X.target) (e : Rank.Dig p h) :
    seed (c,highMap p m a (Pad.extend p hh e)) = X.weighted P c e fa fb := by
  subst t
  exact Pad.zero_cell X hh hl grid valid P fa fb s seed init c hc e

theorem zero_value (zero : x.t=0) (c : ℤ) (hc : c ∈ Grouped.keys x.J.x.C)
    (e : Rank.Dig p x.h) :
    x.dense.result (c,highMap p m x.a (Pad.extend p x.high e)) =
      x.J.D.weighted x.plan c e x.sh.fa x.sh.fb :=
  zero_t x.dense.grid x.J.D x.plan x.high x.middle x.sh.fa x.sh.fb T.serial
    x.dense.result (Seed.supplied T x.dense.data x.sh.fa x.sh.fb x.dense.level)
    T.ready zero c hc e

theorem zero_returned (zero : x.t=0) (done : x.Written base mem) :
    x.J.returnedFixed x.plan base x.sh.fa x.sh.fb mem := by
  intro i hi e
  have hc := Grouped.key_mem x.J.x.C i
  let y := highMap p m x.a (Pad.extend p x.high e)
  have h := (done _ hc y.1 y.2).trans (zero_value zero _ hc e)
  change mem (base+(primaryIndex x.J.x.C (x.J.x.C i)*p^highRows p m x.a +
    (Numbering.labels p (highRows p m x.a) ((highMap p m x.a).symm y)).val)) = _ at h
  rw [primary_index _ _ hi,show (highMap p m x.a).symm y = _ from
    (highMap p m x.a).symm_apply_apply _,Pad.label,←Nat.add_assoc,←x.stride] at h
  exact h

end Stage
end Word3.Probe.Link.Launch
