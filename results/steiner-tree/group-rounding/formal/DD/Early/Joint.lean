import DD.Early.Single
import DD.Early.Opening

namespace DD.Early.Site
open KSum Finset Clock Price Twig Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {c : Site V}

theorem max_overlap (c : Site V) (S) :
    max 0 (c.d-c.sumY S) ≤ c.openDrop S := by
  have x : min c.z (c.limited S) ≤ c.z := min_le_left ..
  have y : min c.z (c.limited S) ≤ c.sumY S := (min_le_right ..).trans (min_le_right ..)
  have g : c.d ≤ c.z := min_le_right ..
  unfold openDrop
  exact max_le (sub_nonneg.mpr x) (sub_le_sub g y)

def same (c : Site V) (A : World V ι) := A.σ {c.first,c.second}

namespace OK
variable (h : c.OK A)
include h
theorem same_range : 0 ≤ c.same A ∧ c.same A ≤ 1 :=
  pair_bounds A.rates.toCover h.part.left.rep h.part.right.rep

theorem pair_lower {l : ℝ} (_hl : 0 ≤ l) :
    (q l)^2 + c.same A*(p l)^2*q l ≤ A.mean l c.both := by
  have x : c.first ∈ A.U := h.part.left.rep
  have y : c.second ∈ A.U := h.part.right.rep
  have e := Four.pair_clear A.rates.toCover x y (t:=l)
  rw [excess,mu_pair A.rates.toCover x y] at e
  have two : decay 2 l = p l^2 := by unfold p;rw [pow_two,←decay_add];norm_num
  have f := tangent 2 (2-c.same A) l
  rw [two] at f
  have g : q l ≤ l := by
    have s := Real.add_one_le_exp (-l)
    rw [q,p,decay,one_mul]
    linarith
  have d := mul_le_mul_of_nonneg_left g (mul_nonneg h.same_range.1 (sq_nonneg (p l)))
  change _ ≤ avg _ _ _ _ _ (clear {c.first,c.second})
  rw [e]
  change _ ≤ (q l)^2 + (decay (2-c.same A) l - p l^2)
  linarith

theorem common_use {l : ℝ} (hl : 0 ≤ l) :
    c.same A*p l^2*q l * A.mean l (fun S => max 0 (c.d-c.sumY S)) ≤
    c.opening A l := by
  have r := A.positive_down hl (f:=c.both) (clear_anti _) c.openMono
  have s := A.nn hl (f:=c.openDrop) fun S _ => (h.drop0 S).1
  have q0 := mul_nonneg (mul_nonneg h.same_range.1 (sq_nonneg (p l))) (q_pos hl)
  apply (mul_le_mul_of_nonneg_left (A.lower hl (fun S _ => c.max_overlap S)) q0).trans
  have v := mul_le_mul_of_nonneg_right (h.pair_lower hl) s
  rw [opening];linarith

theorem common_received : c.same A*E*c.o ≤ Budget.early (c.opening A) + Budget.early (c.pressure A) := by
  have z : c.same A*E*c.o = Budget.early (fun l => c.same A*density 1 3 l*c.o) := by
    rw [Lin.times,Lin.mul,bill1]
  rw [z,←Lin.add]
  refine Budget.compare (by fun_prop) (by fun_prop) ?_
  intro l hl
  have v := h.mixed_resource hl.1.le h.same_range.1 h.same_range.2
  have w := h.common_use hl.1.le
  norm_num only [density]
  linarith only [v,w]

theorem half_share : 2/5 * (allot A 2 c.i c.a c.di + allot A 2 c.j c.b c.dj) +
      3/5*(c.same A*E*c.o) ≤ Budget.early (c.opening A)+Budget.early (c.pressure A) := by
  have b0 : 0 ≤ c.common A*c.z := mul_nonneg (mul_nonneg (by norm_num) (Δ_pos _)) h.z0
  linarith only [h.common_received,h.both_share,h.first_credit,b0]
end OK
end
end DD.Early.Site
