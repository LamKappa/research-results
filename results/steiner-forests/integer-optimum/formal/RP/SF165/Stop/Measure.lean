import RP.SF165.Stop.Slots

/-! The two types of interval exhaust the unit mass. The upper bound
on a fresh pair meeting a covered point does not assume independence. -/

namespace R65.Stop.Units
noncomputable section
open Finset
open scoped Classical

variable {V W : Type} [DecidableEq V] {s b : Finset V} {l : List W} {w : W}
    {a : W → Finset V} {p : V → ℚ} {v : V} {d : V → ℕ} {c : ℚ}

abbrev Draw := Option Cell

def measure : Mean Draw where
  eval f := bulk*f none + weight*∑ i, f (some i)
  mono h := add_le_add (mul_le_mul_of_nonneg_left (h _) bulk_pos.le)
    (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => h _) weight_pos.le)
  const c := by
    rw [sum_const,nsmul_eq_mul,counted,← mul_assoc,← add_mul,total_weight,one_mul]
  add f g := by rw [sum_add_distrib,mul_add,mul_add]; ring
  mul c f := by rw [← mul_sum]; ring

omit [DecidableEq V] in
theorem measure_eval (f : Draw → ℚ) :
    measure.eval f = bulk*f none + weight*∑ i, f (some i) := rfl

omit [DecidableEq V] in
theorem marked (P : Draw → Prop) (h : P none)
    (hc : (univ.filter fun i => P (some i)).card = visits) :
    measure.eval (fun j => mark (P j)) = Cfg.h := by
  rw [measure_eval,mark_yes h,mul_one]
  have he : (∑ i, mark (P (some i))) = (visits:ℚ) := by
    unfold mark
    rw [← sum_filter,sum_const,nsmul_eq_mul,hc,mul_one]
  rw [he,visit_weight]

omit [DecidableEq V] in
theorem pair_mass (P Q : Draw → Prop) (hp : P none) (hq : Q none) :
    Cfg.h^2 ≤ measure.eval (fun j => mark (P j ∧ Q j)) := by
  rw [measure_eval,mark_yes (And.intro hp hq),mul_one]
  apply le_add_of_le_of_nonneg
  · norm_num [bulk,Cfg.h]
  exact mul_nonneg weight_pos.le (sum_nonneg fun _ _ => mark_nn _)

omit [DecidableEq V] in
theorem avoid (P : Draw → Prop) (hp : measure.eval (fun j => mark (P j)) = Cfg.h) :
    measure.eval (fun j => mark (¬P j)) = 1 - Cfg.h := by
  simp only [mark_not,Mean.sub,Mean.const,hp]

omit [DecidableEq V] in
theorem avoid_both (P Q : Draw → Prop) (hp : P none) (hq : Q none)
    (he : measure.eval (fun j => mark (P j)) = Cfg.h)
    (hf : measure.eval (fun j => mark (Q j)) = Cfg.h) :
    (1-Cfg.h)^2 ≤ measure.eval (fun j => mark (¬P j ∧ ¬Q j)) := by
  have h (j : Draw) : mark (¬P j ∧ ¬Q j) =
      1 - mark (P j) - mark (Q j) + mark (P j ∧ Q j) := by
    rw [mark_and,mark_and,mark_not,mark_not]
    ring
  rw [measure.congr h,Mean.add,Mean.sub,Mean.sub,Mean.const,he,hf]
  linarith only [pair_mass P Q hp hq]

omit [DecidableEq V] in
theorem charge {f : Draw → ℚ} {M H : ℚ} (hc : 0 ≤ c)
    (hm : 0 ≤ M) (hl : M ≤ H)
    (hs : f none ≤ M)
    (hb : (∑ i, f (some i)) ≤ visits * (c + 13*Cfg.h/2*M) + Cfg.h*visits*M) :
    measure.eval f ≤ Cfg.h*c + 10*Cfg.h^2*H := by
  have hh : weight*(∑ i, f (some i)) ≤ Cfg.h*(c + 15*Cfg.h/2*M) := by
    calc
      _ ≤ weight * (visits * (c + 13*Cfg.h/2*M) + Cfg.h*visits*M) :=
        mul_le_mul_of_nonneg_left hb weight_pos.le
      _ = weight * visits * (c + 15*Cfg.h/2*M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right weight_le
        (add_nonneg hc (mul_nonneg (div_nonneg
          (mul_nonneg (by norm_num) Cfg.h_pos.le) (by norm_num)) hm))
  have ht := mul_le_mul_of_nonneg_left hs bulk_pos.le
  unfold bulk at ht
  rw [measure_eval]
  unfold bulk
  linarith only [ht,hh,mul_le_mul_of_nonneg_left hl (sq_nonneg Cfg.h),
    mul_nonneg (sq_nonneg Cfg.h) hm]

end
end R65.Stop.Units
