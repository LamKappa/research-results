import RP.SF165.Core.ClockDef

/-! Finite expectations are used for analysis only. The deterministic
driver can enumerate all successors with positive length. -/

namespace R65.Stop
noncomputable section
open Finset
open scoped Classical

structure Mean (X : Type) where
  eval : (X → ℚ) → ℚ
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → eval f ≤ eval g
  const : ∀ c, eval (fun _ => c) = c
  add : ∀ f g, eval (fun x => f x + g x) = eval f + eval g
  mul : ∀ c f, eval (fun x => c * f x) = c * eval f

namespace Mean

variable {X Y I : Type} {f g : X → ℚ} {c : ℚ} (A : Mean X)

theorem congr (h : ∀ x, f x = g x) : A.eval f = A.eval g := congrArg _ (funext h)

theorem upper (h : ∀ x, f x ≤ c) : A.eval f ≤ c :=
  (A.mono (g:=fun _ => c) h).trans_eq (A.const c)

theorem lower (h : ∀ x, c ≤ f x) : c ≤ A.eval f :=
  (A.const c).symm.trans_le (A.mono h)

theorem sub (f g : X → ℚ) : A.eval (fun x => f x - g x) = A.eval f - A.eval g := by
  rw [eq_sub_iff_add_eq,← A.add]
  simp

theorem right (f : X → ℚ) (c : ℚ) : A.eval (fun x => f x * c) = A.eval f * c := by
  rw [mul_comm _ c,← A.mul]
  exact A.congr fun _ => mul_comm ..

theorem sum (S : Finset I) (f : I → X → ℚ) :
    A.eval (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, A.eval (f i) := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty,A.const]
  | @insert i S hi ih => simp only [sum_insert hi,A.add,ih]

def point (x : X) : Mean X where
  eval f := f x
  mono h := h _
  const _ := rfl
  add _ _ := rfl
  mul _ _ := rfl

def bind (B : X → Mean Y) : Mean Y where
  eval f := A.eval fun x => (B x).eval f
  mono h := A.mono fun x => (B x).mono h
  const c := by simp only [Mean.const]
  add f g := by simp only [Mean.add]
  mul c f := by simp only [Mean.mul]

def weighted (S : Finset I) (w : I → ℚ) (v : I → X)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hu : ∑ i ∈ S, w i = 1) : Mean X where
  eval f := ∑ i ∈ S, w i * f (v i)
  mono h := sum_le_sum fun _ hi => mul_le_mul_of_nonneg_left (h _) (hw _ hi)
  const c := by rw [← sum_mul,hu,one_mul]
  add f g := by simp only [mul_add,sum_add_distrib]
  mul c f := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

end Mean

/-- A single event on a finite horizon. -/
def mark (p : Prop) : ℚ := if p then 1 else 0

theorem mark_yes {p} (h : p) : mark p = 1 := ite_eq_left h
theorem mark_no {p} (h : ¬p) : mark p = 0 := ite_eq_right h

theorem mark_nn (p) : 0 ≤ mark p := by unfold mark; split <;> norm_num
theorem mark_le (p) : mark p ≤ 1 := by unfold mark; split <;> norm_num
theorem mark_and (p q) : mark (p ∧ q) = mark p * mark q := by
  by_cases hp : p <;> simp [mark,hp]
theorem mark_not (p) : mark (¬p) = 1 - mark p := by
  by_cases hp : p <;> simp [mark,hp]

end
end R65.Stop
