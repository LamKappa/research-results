import RP.Tempo.Fraction
import RP.Tempo.Branch
namespace Tempo
open QCode
variable {I : Type} {m : Scale} {x : I → Word}
  {a b : I → ℚ} {p q : I → ℕ}

@[simp] theorem wordRat (q : ℚ) : word q=[q] := rfl
@[simp] theorem wordNat (q : ℕ) : word q=[q] := rfl

namespace Ready
theorem fixed {α : Type} [QCode α] (m : Scale) (x : I → Word) (a : α) :
    Ready m x (fun _ => a) := Fast.fixed m _ (word a)

theorem calc2 (h : Ready m x a) (g : Ready m x b)
    (op : Op) (f : ℚ → ℚ → ℚ)
    (he : ∀ u v,op.effect (pair [u] [v])=[f u v])
    (hb : ∀ u v,digits m (f u v) ≤ digits m u+digits m v+2) :
    Ready m x (fun i => f (a i) (b i)) := by
  apply (h.use.both g.use).thenDo
  apply Fast.atom op (fun _ => he ..)
  let sz := fun i => m.size (pair (word (a i)) (word (b i)))
  have h1 (i : I) : digits m (a i) ≤ sz i := (space_lower ..).trans (m.left ..)
  have h2 (i : I) : digits m (b i) ≤ sz i := (space_lower ..).trans (m.right ..)
  have base := ((Small.refl sz).add (Small.refl sz)).add (Small.const _ 2)
  refine ((Small.const _ 4).add ((Small.const _ 2).mul base)).mono ?_
  intro i
  exact (space_upper ..).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ ((hb _ _).trans (Nat.add_le_add_right (Nat.add_le_add (h1 i) (h2 i)) _))) _)

theorem add (h : Ready m x a) (g : Ready m x b) :
    Ready m x (fun i => a i + b i) :=
  h.calc2 g .add (· + ·) (by intros;simp [Op.effect]) (sum_digits _)

theorem mul (h : Ready m x a) (g : Ready m x b) :
    Ready m x (fun i => a i * b i) :=
  h.calc2 g .mul (· * ·) (by intros;simp [Op.effect]) (prod_digits _)

theorem subRat (h : Ready m x a) (g : Ready m x b) :
    Ready m x (fun i => a i - b i) := by
  refine h.calc2 g .sub (· - ·) (by intros;simp [Op.effect]) ?_
  intro u v
  rw [sub_eq_add_neg]
  have he := sum_digits m u (-v)
  cases m <;> simpa only [digits,neg_width] using he

theorem div (h : Ready m x a) (g : Ready m x b) :
    Ready m x (fun i => a i / b i) := by
  refine h.calc2 g .div (· / ·) (by intros;simp [Op.effect]) ?_
  intro u v
  rw [div_eq_mul_inv]
  cases m
  · simp [digits]
  simp only [digits]
  have he := mul_width u v⁻¹
  have hv := inv_width v
  omega

theorem ratLe (h : Ready m x a) (g : Ready m x b) :
    Judge m x (fun i => a i ≤ b i) :=
  (h.use.lex g.use).iff (fun i => by
    have hc : word (b i) < word (a i) ↔ b i < a i :=
      List.lex_singleton_iff (r:=(· < ·)) _ _
    rw [← not_lt,hc,not_lt])

theorem ratMax (h : Ready m x a) (g : Ready m x b) :
    Ready m x (fun i => max (a i) (b i)) :=
  ((h.ratLe g).ite g h).change fun _ => (max_def ..).symm

theorem coe (h : Ready m x p) : Ready m x (fun i => (p i : ℚ)) := h
theorem ofNat (h : Ready m x (fun i => (p i : ℚ))) : Ready m x p := h

theorem addNat (h : Ready m x p) (g : Ready m x q) :
    Ready m x (fun i => p i+q i) :=
  ofNat ((h.coe.add g.coe).change (fun _ => (Nat.cast_add ..).symm))

theorem mulNat (h : Ready m x p) (g : Ready m x q) :
    Ready m x (fun i => p i*q i) :=
  ofNat ((h.coe.mul g.coe).change (fun _ => (Nat.cast_mul ..).symm))

theorem natLe (h : Ready m x p) (g : Ready m x q) :
    Judge m x (fun i => p i ≤ q i) :=
  (h.coe.ratLe g.coe).iff (fun _ => Nat.cast_le)

end Ready
end Tempo
