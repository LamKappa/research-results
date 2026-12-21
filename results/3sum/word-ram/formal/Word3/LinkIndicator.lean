import Word3.LinkBudget
import Word3.LinkEarly
import Word3.LinkLate

/-! The very cells read by the rank verifier, with binary weights for its
indicator panel. Every attempted third test that passed both prior gates
is covered, even when this last test rejects the proposal. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1700
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 480000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W U κ k : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

open Word3.Setup
variable {w : ℕ} {x : Prepare.Data T w} {q : Carry.Pattern (Scale.internal κ x.n)}
    {D : Device} {mem source : Store} {K j i : ℕ}

namespace Library.Room
variable {L : Library T W} (r : L.Room x q D)
include r

theorem early {h l phase : ℕ}
    (P : Rank.Plan p (job x q).dim h (l+0))
    (stored : Stored x q source)
    (hh : h ≤ (job x q).h) (hl : l ≤ (job x q).l) (hp : phase < 2) :
    (job x q).Emit source D.input D.length D.words D.limit L.K L.body
      (L.duration x) phase j l 0 P := by
  intro f g u e _ panel safe
  have band := Band.of_panel panel r.size.address
  exact (r.dock hh).early band hh hl hp (Loaded.of_panel panel) (stored.move e) safe

theorem tail (stored : Stored x q source)
    (hi : i < (job x q).t) (hj : j < (job x q).H) :
    let J := job x q
    let Q := J.D.finish rankOrder J.h J.l (journal x q) i
    (J.D.tailChecks Q.1 Q.2 rankOrder).Reached (J.ordinal j) →
    J.Emit source D.input D.length D.words D.limit L.K L.body
      (L.duration x) 2 j J.l (i+1) (Q.1.lowStep (J.row j)) := by
  intro J Q screen f g u e _ panel safe
  have band := Band.of_panel panel r.size.address
  have h := r.dock (a:=J.h) le_rfl
  have good : (h.sheet band hi.le hj).passed T.block true := screen.2
  have run := h.late (next:=true) band hi.le hj hi good
    (Loaded.of_panel panel) (stored.move e) safe
  exact run

theorem weighted (stored : Stored x q source) :
    (job x q).Weighted source D.input D.length D.words D.limit L.K L.body
      (L.duration x) (journal x q) := by
  constructor
  · exact r.early _ stored (Nat.zero_le _) (Nat.zero_le _) (by decide)
  · intro i hi j _ P _
    exact r.early _ stored hi (Nat.zero_le _) (by decide)
  · intro i hi j _ P _
    exact r.early _ stored le_rfl hi (by decide)
  · intro i hi j hj
    exact r.tail stored hi hj

end Library.Room
end Word3.Probe.Link.Launch

