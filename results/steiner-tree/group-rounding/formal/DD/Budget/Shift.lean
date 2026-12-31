import DD.Budget.Commute
/-! A finite decision tree of right-closed height tests. Integrals of
its bounded pieces have exact translation identities. -/
namespace DD.Budget
noncomputable section

inductive Simple {α : Type} : (ℝ → α) → Prop
  | const (u : α) : Simple (fun _ => u)
  | cut (a : ℝ) {f g : ℝ → α} (l : Simple f) (r : Simple g) :
    Simple (fun t => if t ≤ a then f t else g t)

namespace Simple
variable {α β γ : Type} {f : ℝ → α} {g : ℝ → β}
theorem map (h : Simple f) (k : α → β) :
    Simple (fun t => k (f t)) := by
  induction h with
  | const => exact .const _
  | cut a l r u v => simpa only [apply_ite k] using cut a u v

theorem zip (h : Simple f) (m : Simple g) (k : α → β → γ) :
    Simple (fun t => k (f t) (g t)) := by
  induction h with
  | const => exact m.map _
  | @cut a u v _ _ l r =>
    convert cut a l r using 1
    funext t;dsimp only;split <;> rfl

theorem delay (h : Simple f) (x : ℝ) : Simple (fun t => f (t+x)) := by
  induction h with
  | const => exact .const _
  | cut a fa fb p q =>
    convert cut (a-x) p q using 1
    funext t
    simp only [le_sub_iff_add_le]

def strip (f : ℝ → ℝ) (a : ℝ) (u : ℝ) := if u ≤ a then f u else 0
theorem strip_sum {f g : ℝ → ℝ} (a b : ℝ) :
    strip (fun t => if t ≤ b then f t else g t) a =
    strip g a + strip f (min a b) - strip g (min a b) := by
  funext t
  simp only [strip,Pi.add_apply,Pi.sub_apply,le_min_iff]
  by_cases x : t ≤ a <;> by_cases y : t ≤ b <;> simp [x,y]

theorem length_one (b c : ℝ) : width (strip (fun _ => c) b) = c * max 0 b := by
  have e : strip (fun _ => c) b = fun t => c*upto b t := by
    funext t;rw [strip,upto];split <;> simp
  rw [e,Lin.mul,length]

theorem shift {x : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ} (h : Simple f) (a : ℝ) :
    width (fun t => strip f a (t+x)) = width (strip f a) - width (strip f (min a x)) := by
  induction h generalizing a with
  | const v =>
    have eq : (fun t => strip (fun _ => v) a (t+x)) = strip (fun _ => v) (a-x) := by
      funext t; simp only [strip,le_sub_iff_add_le]
    rw [eq,length_one,length_one,length_one]
    have s : max 0 (a-x) = max 0 a - max 0 (min a x) := by
      simp only [min_def,max_def];split_ifs <;> linarith
    rw [s,mul_sub]
  | @cut b l r hl hr p q =>
    simp only [strip_sum,Pi.add_apply,Pi.sub_apply,map_add,map_sub,Lin.add,Lin.sub]
    rw [q,p,q]
    rw [show min (min a x) b = min (min a b) x by
      simp only [min_assoc,min_comm x b]]
    ring

theorem finite_shift {x H : ℝ} (hx : 0 ≤ x) {f : ℝ → ℝ} (h : Simple f)
    (stop : ∀ y, H < y → f y = 0) :
    width (fun t => f (t+x)) = width f - width (strip f x) := by
  have id : strip f H = f := by
    funext t;rw [strip];split; rfl; exact (stop _ (lt_of_not_ge ‹_›)).symm
  have cut : strip f (min H x) = strip f x := by
    funext t;by_cases le : t ≤ H
    · simp [strip,le]
    · simp [strip,stop t (lt_of_not_ge le)]
  have e := h.shift hx H
  rwa [cut,id] at e

end Simple
end
end DD.Budget
