import Word3.LinkPadFull

/-! With no tail the physically computed level is exactly zero.
Consequently the dense seed already equals the weighted cell and no
correction pass, nonzero mask or extra-level estimate is required. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}
namespace Pad
open Rank

variable {h l t n a : ℕ} {α : Type} (X : Data α p n) (P : Rank.Plan p n h (l+t))
    (hh : h ≤ highRows p m a) (hl : l ≤ lowRows p m a)

variable {z : ℕ}

theorem zero_level (grid : Grid p m a z) :
    (selected p m a 0).val=0 := by
  have cap {A B i j : ℕ} (low : A ≤ z^i) (high : z^j ≤ B) (e : i ≤ j) : A ≤ B :=
    low.trans ((Nat.pow_le_pow_right grid.pos e).trans high)
  have q : 2^bitsPer p m a ≤ p^tailRows p m a :=
    grid.direct_range.1.trans (cap grid.direct_range.2 grid.dimensions.2.2.2.2.1 (by decide))
  have h := Rank.chosen_feasible (bitsPer p m a) (p^0) (p^tailRows p m a)
  rcases h with h | h
  · exact h
  · rw [pow_zero,one_mul] at h
    have small := Nat.le_of_mul_le_mul_right
      ((h.trans q).trans_eq (one_mul (p^tailRows p m a)).symm)
      (Nat.pow_pos (NeZero.pos p))
    have he := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
      (small.trans_eq (pow_zero 2).symm)
    exact Nat.eq_zero_of_le_zero he

theorem zero_read {b : Orbit.Fixed p (25*m)} (grid : Grid p m a z)
    (valid : Axes.Ready b) (L : Physical p m a α 0) (fa fb : α → ℤ)
    (s : Serial p b) (seed : Buffer α p (directRows p m a) (Fin a)
      (HeaderSpace p (25*m)) (SourceEnd p (25*m)))
    (init : Seeded b (candidate b a) L fa fb s
      (Nat.le_of_lt_succ (selected p m a 0).isLt) seed)
    (c : α) (hc : c ∈ L.target) (e : Direct p (directRows p m a)) (f : Full p (25*m) a) :
    seed (c,e,f) = Probe.Cell L fa fb c e f := by
  let j := Nat.le_of_lt_succ (selected p m a 0).isLt
  have h := all_cells b (candidate b a) L (rightAt p m a) (leftAt p m a 0) fa fb s j
    valid.certified grid.pbig seed init c hc e f
  have he {u : ℕ} (hu : u ≤ ell p (directRows p m a)) (hz : u=0) :
      adjust b (candidate b a) L (rightAt p m a) (leftAt p m a 0) fa fb hu seed = seed := by
    subst u
    unfold adjust
    rw [moves_zero]
    simp
  exact (congrFun (he j (zero_level grid)).symm (c,e,f)).trans h

theorem zero_cell {b : Orbit.Fixed p (25*m)} (grid : Grid p m a z)
    (valid : Axes.Ready b) (P : Rank.Plan p n h (l+0)) (fa fb : α → ℤ)
    (s : Serial p b) (seed : Buffer α p (directRows p m a) (Fin a)
      (HeaderSpace p (25*m)) (SourceEnd p (25*m)))
    (init : Seeded b (candidate b a) (labels X P hh hl) fa fb s
      (Nat.le_of_lt_succ (selected p m a 0).isLt) seed)
    (c : α) (hc : c ∈ X.target) (e : Dig p h) :
    seed (c,highMap p m a (extend p hh e)) = X.weighted P c e fa fb :=
  (zero_read grid valid _ fa fb s seed init c hc _ _).trans
    (weighted X P hh hl c e fa fb)

end Pad
end Word3.Probe.Link.Launch
