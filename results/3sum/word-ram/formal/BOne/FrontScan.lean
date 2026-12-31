import BOne.FrontStep

/-! An ordered, deterministic scan. The default is never used on an
actual assignment of a coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne.Front
open Finset Word3.Rank
variable {V W B Z M : Type} {p n : ℕ}
  [Fintype V] [Fintype W] [Fintype B] (D : Front V W B Z p n)
  (f : M → Z → ZMod p) (order : List M) (seed : M)

def scan : ℕ → Fin n → M
  | 0 => fun _ => seed
  | j+1 =>
    let r := scan j
    if h : j < n then
      let i : Fin n := ⟨j,h⟩
      let pick := Test.pick (D.first f r i) (D.second f r i) (D.first f r i) order
      Function.update r i (pick.getD seed)
    else r

private theorem growth {p j n X Y C X₀ : ℕ} (hp : 0 < p) (hj : j < n)
    (prev : X * p^(2*j) ≤ 8^j*(X₀+j*(C*p^(2*n))))
    (step : Y * p^2 ≤ 8*(X + p*(C*p^(n-j)))) :
    Y * p^(2*(j+1)) ≤ 8^(j+1)*(X₀+(j+1)*(C*p^(2*n))) := by
  have h : p * (C*p^(n-j)) * p^(2*j) ≤ 8^j*(C*p^(2*n)) := by
    have hr : p^(1+(n-j)+2*j) ≤ p^(2*n) := Nat.pow_le_pow_right hp (by omega)
    calc
      _ = C*p^(1+(n-j)+2*j) := by rw [pow_add,pow_add,pow_one];ring
      _ ≤ C*p^(2*n) := Nat.mul_le_mul_left _ hr
      _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  calc
    _ = Y*p^2*p^(2*j) := by rw [show 2*(j+1) = 2 + 2*j by omega,pow_add,mul_assoc]
    _ ≤ 8*(X + p*(C*p^(n-j))) * p^(2*j) := Nat.mul_le_mul_right _ step
    _ = 8*(X*p^(2*j) + p*(C*p^(n-j))*p^(2*j)) := by ring
    _ ≤ 8*(8^j*(X₀+j*(C*p^(2*n))) + 8^j*(C*p^(2*n))) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add prev h)
    _ = _ := by rw [pow_succ];ring

variable [Fact p.Prime] [Fintype M] [Nonempty M]
theorem run (menu : Menu.Uniform f) (all : ∀ m, m ∈ order) {j : ℕ} (hj : j ≤ n) :
    let r := D.scan f order seed j
    (D.kept f r j).card * p^j ≤ 8^j * Fintype.card V ∧
    (D.supply f r j).card * p^(2*j) ≤
      8^j * (Fintype.card W + j * (Fintype.card B * p^(2*n))) := by
  induction j with
  | zero =>
    simp only [pow_zero,mul_zero,mul_one,zero_mul,one_mul,add_zero]
    exact ⟨card_le_univ _,card_le_univ _⟩
  | succ j ih =>
    have h : j < n := hj
    obtain ⟨h1,h2⟩ := ih h.le
    let r := D.scan f order seed j
    obtain ⟨m,hm,ha,hb⟩ := D.next_pair r menu ⟨j,h⟩ order all
    have e : D.scan f order seed (j+1) = Function.update r ⟨j,h⟩ m := by
      rw [scan,dite_eq_left h]
      change Function.update r ⟨j,h⟩ (Test.pick _ _ _ order |>.getD seed) = _
      rw [hm];rfl
    rw [e]
    constructor
    · let Y := (D.kept f (Function.update r ⟨j,h⟩ m) (j+1)).card
      calc
        _ = Y*p*p^j := by rw [pow_succ'];exact (mul_assoc _ _ _).symm
        _ ≤ 8*(D.kept f r j).card*p^j := Nat.mul_le_mul_right _ ha
        _ ≤ _ := by rw [mul_assoc,pow_succ',mul_assoc];exact Nat.mul_le_mul_left _ h1
    · exact growth (Fact.out : p.Prime).pos h h2 hb

theorem final_bounds (menu : Menu.Uniform f) (all : ∀ m, m ∈ order) :
    let r := D.scan f order seed n
    (D.kept f r n).card * p^n ≤ 8^n * Fintype.card V ∧
    (D.supply f r n).card * p^(2*n) ≤
      8^n * (Fintype.card W + n * (Fintype.card B * p^(2*n))) :=
  D.run f order seed menu all le_rfl

end BOne.Front
