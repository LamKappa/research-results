import RP.SF167.Constants

/-! Three point averages. Singles and segments are encoded by repeating a vertex.
The inequalities on each diagonal and each *symmetrized* off-diagonal are
necessary here. Averaging only the three diagonal inequalities would be unsound. -/
namespace R65.Rate

abbrev Three (α : Type) := Fin 3 → α

def tri {α : Type} (x y z : α) : Three α := fun i =>
  if i.val = 0 then x else if i.val = 1 then y else z

@[simp] theorem tri_zero {α : Type} (x y z : α) : tri x y z 0 = x := rfl
@[simp] theorem tri_one {α : Type} (x y z : α) : tri x y z 1 = y := rfl
@[simp] theorem tri_two {α : Type} (x y z : α) : tri x y z 2 = z := rfl

theorem three_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

structure W3 where
  x : ℚ
  y : ℚ
  z : ℚ

def W3.Good (m : W3) : Prop := 0 ≤ m.x ∧ 0 ≤ m.y ∧ 0 ≤ m.z ∧ m.x+m.y+m.z = 1
def W3.avg (m : W3) (h : Three ℚ) : ℚ := m.x*h 0 + m.y*h 1 + m.z*h 2

def checks : List (Fin 3 × Fin 3) :=
  [(0,0), (0,1), (0,2), (1,1), (1,2), (2,2)]

variable {m : W3} {f g : Three ℚ}
theorem W3.avg_mono (hm : m.Good) (h : ∀ i, f i ≤ g i) :
    m.avg f ≤ m.avg g :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h 0) hm.1)
    (mul_le_mul_of_nonneg_left (h 1) hm.2.1))
    (mul_le_mul_of_nonneg_left (h 2) hm.2.2.1)

theorem W3.avg_const (hm : m.Good) (x : ℚ) : m.avg (fun _ => x) = x := by
  unfold avg
  rw [← add_mul, ← add_mul, hm.2.2.2, one_mul]

theorem W3.avg_le (hm : m.Good) {x : ℚ} (h : ∀ i, f i ≤ x) : m.avg f ≤ x :=
  (m.avg_mono hm h).trans_eq (m.avg_const hm x)
theorem W3.le_avg (hm : m.Good) {x : ℚ} (h : ∀ i, x ≤ f i) : x ≤ m.avg f :=
  (m.avg_const hm x).symm.trans_le (m.avg_mono hm h)

theorem W3.avg_add (m : W3) (f g : Three ℚ) :
    m.avg (fun i => f i + g i) = m.avg f + m.avg g := by unfold avg; ring
theorem W3.avg_sub (m : W3) (f g : Three ℚ) :
    m.avg (fun i => f i - g i) = m.avg f - m.avg g := by unfold avg; ring
theorem W3.avg_neg (m : W3) (f : Three ℚ) :
    m.avg (fun i => -f i) = -m.avg f := by unfold avg; ring
theorem W3.avg_mul (m : W3) (x : ℚ) (f : Three ℚ) :
    m.avg (fun i => x * f i) = x * m.avg f := by unfold avg; ring
theorem W3.avg_mul' (m : W3) (f : Three ℚ) (x : ℚ) :
    m.avg (fun i => f i * x) = m.avg f * x := by unfold avg; ring
theorem W3.avg_div (m : W3) (f : Three ℚ) (x : ℚ) :
    m.avg (fun i => f i / x) = m.avg f / x := by
  simp only [div_eq_mul_inv, avg_mul']
theorem W3.avg_ite (m : W3) (p : Prop) [Decidable p] (f g : Three ℚ) :
    m.avg (fun i => if p then f i else g i) = if p then m.avg f else m.avg g := by
  split <;> rfl
theorem W3.avg_swap (m : W3) (h : Fin 3 → Fin 3 → ℚ) :
    m.avg (fun i => m.avg (fun j => h i j)) =
    m.avg (fun j => m.avg (fun i => h i j)) := by unfold avg; ring

theorem W3.polar (hm : m.Good) {h : Fin 3 → Fin 3 → ℚ} {x : ℚ}
    (test : ∀ ij ∈ checks, 2*x ≤ h ij.1 ij.2 + h ij.2 ij.1) :
    x ≤ m.avg (fun i => m.avg (fun j => h i j)) := by
  have ok : ∀ i j, 2*x ≤ h i j + h j i := by
    intro i j
    rcases three_cases i with rfl | rfl | rfl <;>
      rcases three_cases j with rfl | rfl | rfl <;>
      first | exact test (_,_) (by decide) | rw [add_comm]; exact test (_,_) (by decide)
  have u := m.le_avg hm (f:=fun i => m.avg (fun j => h i j + h j i))
    (fun i => m.le_avg hm (ok i))
  simp only [avg_add] at u
  linarith only [u,m.avg_swap h]

/-- Rectangular patches split along the increasing diagonal. -/
def unitW (p q : ℚ) : W3 :=
  if p ≤ q then ⟨1-q, q-p, p⟩ else ⟨1-p, p-q, q⟩
def unitX (p q : ℚ) : Three ℚ :=
  tri 0 (if p ≤ q then 0 else 1) 1
def unitY (p q : ℚ) : Three ℚ :=
  tri 0 (if p ≤ q then 1 else 0) 1

theorem unit_ok {p q : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (unitW p q).Good ∧ (unitW p q).avg (unitX p q) = p ∧
      (unitW p q).avg (unitY p q) = q := by
  by_cases h : p ≤ q <;> simp [unitW, unitX, unitY, W3.avg, W3.Good,h] <;>
    repeat' first | constructor | linarith

end R65.Rate
