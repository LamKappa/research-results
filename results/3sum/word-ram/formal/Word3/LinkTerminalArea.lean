import Word3.LinkDock

/-! A common terminal layout. The original-position weight pair starts
above the rank arena, and the selected-product workspace follows both
lists. The clock and scratch exponent are inherited from the same call. -/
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

namespace Terminal

def offset (z : ℕ) := z^26606000
def work (n z : ℕ) := offset z + 2*n+1

theorem norm {n z u : ℕ} (h : Scale.Fits u n z) :
    offset z ≤ (n+2)^2 := by
  exact (relax (Nat.zero_lt_of_lt h.positive) le_rfl
    (by decide : 26606000 ≤ (Scale.reserve-1)*2)).trans <|
    (show z^((Scale.reserve-1)*2) ≤ n^2 by rw [pow_mul];exact Nat.pow_le_pow_left h.large 2).trans
      (Nat.pow_le_pow_left (Nat.le_add_right ..) 2)

private theorem room_aux {z n c K : ℕ} (hz : 6 ≤ z) (hn : n ≤ z^Scale.reserve)
    (hk : K ≤ n) (hc : c ≤ z^26604802) :
    work n z + (K+c+z^26604804) ≤ 2*offset z := by
  have pos : 0 < z := by omega
  have n0 := relax pos hn (by decide : Scale.reserve ≤ 26604804)
  have c0 := relax pos hc (by decide : 26604802 ≤ 26604804)
  have h1 : 1 ≤ z^26604804 := relax pos (Axes.one pos) (by decide)
  have h₀ : 6*z^26604804 ≤ offset z :=
    relax pos (times (Axes.one hz) le_rfl) (by decide : 1+26604804 ≤ 26606000)
  unfold work
  omega

theorem area (hk : K ≤ x.n) :
    work x.n x.z + reserve (job x q) K x.z ≤ 2*offset x.z :=
  room_aux ((by decide : 6 ≤ 100000000).trans x.grid.zbig) x.fitted.enough hk
    (Budget.space_bound x.grid (x.ok.lengthC.trans x.fitted.enough))

theorem positions (x : Prepare.Data T w) (q : Carry.Pattern (Scale.internal κ x.n)) :
    offset x.z + ((job x q).x.a+(job x q).x.b) ≤ work x.n x.z := by
  have ha : (job x q).x.a ≤ x.n := x.ok.lengthA
  have hb : (job x q).x.b ≤ x.n := x.ok.lengthB
  unfold work
  omega

theorem label_bound (x : Prepare.Data T w) (q : Carry.Pattern (Scale.internal κ x.n)) :
    (job x q).power ≤ offset x.z := by
  unfold Job.power
  rw [pow_add p ((job x q).h+(job x q).l)]
  exact relax x.grid.pos (times x.grid.prefix_range.2 x.grid.dimensions.2.2.2.2.2) (by decide)

end Terminal
end Word3.Probe.Link.Launch

