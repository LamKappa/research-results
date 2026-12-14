import KSum.Network
/-! Finite lotteries for the *existence* analysis of the initial prices.
They are not an extra argument of the Turing machine. -/
namespace ST

inductive Law (α : Type) : Type where
  | pure (x : α)
  | mix (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (lhs rhs : Law α)

namespace Law
variable {α β γ : Type}

noncomputable def avg (f : α → ℝ) : Law α → ℝ
  | .pure x => f x
  | .mix p _ _ l r => p * avg f l + (1 - p) * avg f r

def Mem (x : α) : Law α → Prop
  | .pure a => x = a
  | .mix _ _ _ l r => Mem x l ∨ Mem x r

instance : Membership α (Law α) := ⟨fun l x => Mem x l⟩

@[simp] theorem mem_pure {x a : α} : x ∈ Law.pure a ↔ x = a := Iff.rfl

@[simp] theorem mem_mix {x : α} {p : ℝ} {h k} {l r : Law α} :
    x ∈ Law.mix p h k l r ↔ x ∈ l ∨ x ∈ r := Iff.rfl

def bind (l : Law α) (f : α → Law β) : Law β :=
  match l with
  | .pure a => f a
  | .mix p h k u v => .mix p h k (bind u f) (bind v f)

def map (l : Law α) (f : α → β) : Law β := l.bind fun a => .pure (f a)

noncomputable def fair (l r : Law α) : Law α :=
  .mix (1/2) (by norm_num) (by norm_num) l r

noncomputable def bit : Law Bool := fair (.pure true) (.pure false)

@[simp] theorem mem_bind {l : Law α} {f : α → Law β} {b} :
    b ∈ l.bind f ↔ ∃ a ∈ l, b ∈ f a := by
  induction l with
  | pure => simp [bind]
  | mix p h k u v hu hv =>
    simp only [bind,mem_mix,hu,hv]
    constructor
    · rintro (⟨a,ha,hb⟩ | ⟨a,ha,hb⟩)
      · exact ⟨a,.inl ha,hb⟩
      · exact ⟨a,.inr ha,hb⟩
    · rintro ⟨a,h',hb⟩
      exact h'.elim (fun ha => .inl ⟨a,ha,hb⟩) fun ha => .inr ⟨a,ha,hb⟩

@[simp] theorem mem_map {l : Law α} {f : α → β} {b} :
    b ∈ l.map f ↔ ∃ a ∈ l, f a = b := by simp [map,eq_comm]

@[simp] theorem avg_pure (a : α) (f : α → ℝ) : (Law.pure a).avg f = f a := rfl

theorem avg_bind (l : Law α) (f : α → Law β) (g : β → ℝ) :
    (l.bind f).avg g = l.avg (fun a => (f a).avg g) := by
  induction l with
  | pure => rfl
  | mix p h k l r hl hr => simp only [bind,avg,hl,hr]

theorem avg_map (l : Law α) (f : α → β) (g : β → ℝ) :
    (l.map f).avg g = l.avg (fun a => g (f a)) := by rw [map, avg_bind]; rfl

theorem avg_fair (l r : Law α) (f : α → ℝ) :
    (fair l r).avg f = (l.avg f + r.avg f)/2 := by
  rw [fair,avg]; ring

theorem avg_bit (f : Bool → ℝ) : bit.avg f = (f true + f false)/2 :=
  avg_fair _ _ _

@[simp] theorem avg_const (l : Law α) (c : ℝ) : l.avg (fun _ => c) = c := by
  induction l with
  | pure => rfl
  | mix p h k l r hl hr => rw [avg,hl,hr]; ring

theorem avg_add (l : Law α) (f g : α → ℝ) :
    l.avg (fun x => f x + g x) = l.avg f + l.avg g := by
  induction l with
  | pure => rfl
  | mix p h k l r hl hr => rw [avg,hl,hr,avg,avg]; ring

theorem avg_mul (l : Law α) (a : ℝ) (f : α → ℝ) :
    l.avg (fun x => a * f x) = a * l.avg f := by
  induction l with
  | pure => rfl
  | mix p h k l r hl hr => rw [avg,hl,hr,avg]; ring

theorem avg_sub (l : Law α) (f g : α → ℝ) :
    l.avg (fun x => f x - g x) = l.avg f - l.avg g := by
  induction l with
  | pure => rfl
  | mix p h k l r hl hr => rw [avg,hl,hr,avg,avg]; ring

theorem avg_div (l : Law α) (f : α → ℝ) (a : ℝ) :
    l.avg (fun x => f x / a) = l.avg f / a := by
  simp only [div_eq_inv_mul, avg_mul]

theorem avg_comm (l : Law α) (r : Law β) (f : α → β → ℝ) :
    l.avg (fun x => r.avg (f x)) = r.avg (fun y => l.avg fun x => f x y) := by
  induction l with
  | pure => rfl
  | mix p h k u v hu hv => simp only [avg,hu,hv,avg_add,avg_mul]

theorem mono (l : Law α) {f g : α → ℝ} (h : ∀ x ∈ l, f x ≤ g x) :
    l.avg f ≤ l.avg g := by
  induction l with
  | pure x => exact h x rfl
  | mix p lo hi u v hu hv =>
    rw [avg,avg]
    exact add_le_add (mul_le_mul_of_nonneg_left (hu (fun x hx => h x (.inl hx))) lo)
      (mul_le_mul_of_nonneg_left (hv (fun x hx => h x (.inr hx))) (sub_nonneg.mpr hi))

theorem congr (l : Law α) {f g : α → ℝ} (h : ∀ x ∈ l, f x = g x) :
    l.avg f = l.avg g :=
  le_antisymm (l.mono (fun x hx => (h x hx).le)) (l.mono (fun x hx => (h x hx).ge))

theorem obtain_le (l : Law α) (f : α → ℝ) : ∃ x ∈ l, f x ≤ l.avg f := by
  induction l with
  | pure x => exact ⟨x,rfl,le_rfl⟩
  | mix p lo hi u v hu hv =>
    rw [avg]
    obtain ⟨a,ha,la⟩ := hu
    obtain ⟨b,hb,lb⟩ := hv
    rcases le_total (u.avg f) (v.avg f) with h|h
    · refine ⟨a,.inl ha,la.trans ?_⟩
      linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hi)]
    · refine ⟨b,.inr hb,lb.trans ?_⟩
      linarith [mul_le_mul_of_nonneg_left h lo]

end Law
end ST
