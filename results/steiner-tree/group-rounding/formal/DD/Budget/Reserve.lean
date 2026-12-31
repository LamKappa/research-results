import DD.Budget.Clock
import DD.Budget.Width
/-! The excess of a real saving over a deterministic toll pays all the
reserved layers, less the mass cap times the toll. This is sufficient to
honor upward turns in the same finite forest. -/
namespace DD.Budget.World
open Finset Clock
noncomputable section

variable {V I : Type} [DecidableEq V] (a : World V I)
def mass (f : Finset V → ℝ) (t : ℝ) := a.last (fun S => upto (f S) t)
def cutback (f : Finset V → ℝ) (F : ℝ) (t : ℝ) := min F (a.mass f t)
def bank (f : Finset V → ℝ) (F : ℝ) := width (a.cutback f F)
def living (S : Finset V) : ℝ := if S = ∅ then 0 else 1
def size := a.last living

variable {a} {f : Finset V → ℝ} {C F L H : ℝ}

structure Saving (a : World V I) (f : Finset V → ℝ) (H : ℝ) : Prop where
  zero : f ∅ = 0
  range : ∀ S ⊆ a.U, 0 ≤ f S ∧ f S ≤ H

namespace Saving
variable (h : a.Saving f H)
include h

theorem h0 : 0 ≤ H := (h.range ∅ (empty_subset _)).1.trans (h.range _ (empty_subset _)).2

theorem bound {l : ℝ} (hl : 0 < l) :
    0 ≤ a.mass f l ∧ a.mass f l ≤ a.size := by
  have e : upto (f ∅) l = 0 := by simp [h.zero,upto,hl.not_ge]
  constructor
  · have p := a.night_le (f:=0) (g:=fun S => upto (f S) l) rfl e
      (fun S _ => upto_nonneg (f S) l)
    rw [map_zero] at p;exact p
  · refine a.night_le e (by simp [living]) ?_
    intro S _
    by_cases z : S=∅
    · subst S;rw [e];simp [living]
    · rw [living,ite_eq_right z];exact upto_le _ _

theorem beyond {l : ℝ} (hl : H < l) : a.mass f l = 0 := by
  have e := a.total_ext (f:=fun S => upto (f S) l) (g:=0) late
    (fun S hs => ite_eq_right (((h.range S hs).2.trans_lt hl).not_ge))
  rw [map_zero] at e
  exact e

theorem amount : width (a.mass f) = a.last f := by
  obtain ⟨f0,hr⟩ := h
  have k := a.move late width (fun t S => upto (f S) t)
  refine k.trans (a.total_ext late ?_)
  intro S sub
  exact paid_upto (hr _ sub).1

theorem debit (hL : 0 ≤ L) :
    width (fun t => a.last (fun S => slab L (f S) t)) =
      a.last (fun S => max 0 (f S-L)) := by
  have k := a.move late width (fun t S => slab L (f S) t)
  refine k.trans (a.total_ext late ?_)
  intro S sub
  rw [width_slab,max_eq_right (h.range _ sub).1,max_eq_right (le_min hL (h.range _ sub).1)]
  rcases le_total L (f S) with r|r
  · rw [min_eq_left r,max_eq_right (sub_nonneg.mpr r)]
  · rw [min_eq_right r,max_eq_left (sub_nonpos.mpr r),sub_self]

theorem available (p : 0 ≤ F) :
    0 ≤ a.bank f F ∧ a.bank f F ≤ F*H := by
  have r := spatial_expr (a.cutback f F) (c:=F) (z:=H)
    (fun t ht => ⟨le_min p (h.bound ht).1,min_le_left ..⟩)
    (fun t _ ht => by rw [cutback,h.beyond ht,min_eq_right p])
  rwa [max_eq_right h.h0] at r

theorem due (p : 0 ≤ F) (l : 0 ≤ L) :
    a.bank f F - F*L ≤ a.last (fun S => max 0 (f S-L)) := by
  let g (t : ℝ) := a.last (fun S => slab L (f S) t)
  have g1 {t} (ht : t ≤ L) : g t = 0 := by
    have e : (fun S => slab L (f S) t) = (0 : Finset V → ℝ) :=
      funext fun S => ite_eq_right (fun h => ht.not_gt h.1)
    dsimp only [g];rw [e,map_zero]
  have g2 {t} (ht : L < t) : g t = a.mass f t := by
    have e : (fun S => slab L (f S) t) = (fun S => upto (f S) t) := by
      funext S;simp [slab,upto,ht]
    dsimp only [g];rw [e];rfl
  have b : a.bank f F ≤ width (fun t => F*upto L t + g t) := by
    refine width_le (u:=max L H) (c:=F+a.size) ?_ ?_ ?_
    · intro t ht
      rw [cutback,upto]
      split
      · rename_i e;rw [g1 e,mul_one,add_zero];exact min_le_left ..
      · rename_i e;rw [g2 (lt_of_not_ge e),mul_zero,zero_add];exact min_le_right ..
    · intro t h0 _
      obtain ⟨hl,hh⟩ := max_lt_iff.mp h0
      rw [cutback,h.beyond hh,min_eq_right p,upto,ite_eq_right hl.not_ge,g2 hl,
        h.beyond hh,mul_zero,zero_add]
    · intro t ht
      have r := h.bound ht
      have z : 0 ≤ a.cutback f F t := le_min p r.1
      have c : g t ≤ a.size := by
        rcases le_or_gt t L with k|k
        · rw [g1 k];exact r.1.trans r.2
        · rw [g2 k];exact r.2
      exact (sub_le_self _ z).trans (add_le_add (mul_le_of_le_one_right p (upto_le L t)) c)
  rw [Lin.add,Lin.mul,paid_upto l,show width g = _ from h.debit l] at b
  linarith

end Saving
end
end DD.Budget.World
