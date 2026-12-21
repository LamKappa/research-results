import Word3.ProbeTotals

/-! A simultaneous upper bound on the two dictionaries, their ticket
and query lists, lists of passes and moves, and the addressable result
array. This measures indices and nodes, not yet machine-word locations. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8000
namespace Word3.Probe.Axes
open Orbit Orbit.Shifts

variable {p m a z : ℕ}

open Finset
variable [Fact p.Prime] {b : Fixed p (25*m)} {α : Type} {v j : ℕ}

def working (b : Fixed p (25*m)) (L : Physical p m a α v) (hj : j ≤ bitsPer p m a)
    (s : copiesOf b a) (g : Name p (directRows p m a)) :=
  let ad := Phys.adapter p b s.2.1 (candidate b a) g s.2.2
  let l := leftAt p m a v
  let r := rightAt p m a
  grouping L ad g r l + copies b (candidate b a) g L s + L.right.card +
    (requests L g).card + Fintype.card (copiesOf b a) + (moves hj).card +
    L.target.card * p^highRows p m a

theorem grouping_cap (h : Grid p m a z) (L : Physical p m a α v)
    (hl : Lengths L z) (hv : v ≤ tailRows p m a)
    (s : copiesOf b a) (g : Name p (directRows p m a)) :
    grouping L (Phys.adapter p b s.2.1 (candidate b a) g s.2.2) g
      (rightAt p m a) (leftAt p m a v) ≤ z^26604804 := by
  apply le_trans (storage_bound _ _ _ _ _).2
  apply le_trans _ (h.peak_width L hv hl)
  refine Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _)
  rw [←ticket_rows]
  exact tickets_max b (candidate b a) g s.2.2 L

theorem resident (h : Grid p m a z) (hb : Ready b) (L : Physical p m a α v)
    (hl : Lengths L z) (hv : v ≤ tailRows p m a) (hj : j ≤ bitsPer p m a)
    (s : copiesOf b a) (g : Name p (directRows p m a)) :
    working b L hj s g ≤ z^26604805 := by
  have h₁ := grouping_cap h L hl hv s g
  have h₂ : copies b (candidate b a) g L s ≤ z^26604804 := by
    have hu := times hl.left (times h.ell_pow h.free_width.le)
    rw [← pow_add] at hu
    exact (tickets_max b (candidate b a) g s.2.2 L).trans (relax h.pos hu (by decide))
  have h₃ : L.right.card ≤ z^26604804 := relax h.pos hl.right (by decide)
  have h₄ : (requests L g).card ≤ z^26604804 := by
    rw [request_rows]
    exact relax h.pos (times hl.target ((Nat.pow_le_pow_right (by decide)
      (Nat.sub_le (ell p (directRows p m a)) (Shifts.weight g))).trans h.ell_pow)) (by decide)
  have h₅ : Fintype.card (copiesOf b a) ≤ z^26604804 :=
    relax h.pos (pass_grid h hb) (by decide)
  have h₆ : (moves hj).card ≤ z^26604804 := by
    have hp : (moves hj).card ≤ 2^j := by have hh := moves_count hj;omega
    exact hp.trans ((Nat.pow_le_pow_right (by decide) hj).trans
      (relax h.pos h.ell_pow (by decide)))
  have h₇ : L.target.card*p^highRows p m a ≤ z^26604804 :=
    relax h.pos (times hl.target h.dimensions.2.1) (by decide)
  unfold working
  dsimp only
  have h₈ := Nat.mul_le_mul_right (z^26604804)
    (show 7≤z from (by decide : 7 ≤ 100000000).trans h.zbig)
  rw [←pow_succ',show 26604804+1 = 26604805 by decide] at h₈
  exact (show _ ≤ 7*z^26604804 by omega).trans h₈

end Word3.Probe.Axes
