import BOne.ColTop

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8000
namespace BOne.Bins
open Word3 Word3.Columns Word3.Ram Word3.Zero.Low
variable {κ m a p n g K : ℕ} [hp : Fact p.Prime]

theorem p_high (cfg : Dims.Settings κ p m a) (hn : Dims.cutoff κ p m a ≤ n) :
    p^high p m a n ≤ (n+2)^2 :=
  ((Dims.large_fit cfg hn).high_small.trans (Nat.le_add_right _ 2)).trans
    (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)

theorem high_small (cfg : Dims.Settings κ p m a) :
    Tiny (fun n : Large κ p m a => n.val) (fun n => high p m a n.val) := by
  refine LogCount.tiny ⟨Seven.highBits*m,?_⟩
  intro x
  exact Nat.mul_le_mul_left _ ((Dims.large_fit cfg x.property).steps_bound.trans (Nat.le_succ _))

omit hp in
private theorem card_power {r q : ℕ} (h : Size.Fits p m r q n)
    {x : Instance} (hx : Admissible x n κ g) :
    x.c * p ^ Size.high m r ≤ Size.level p m r ^ Seven.memBits := by
  have e := Nat.mul_le_mul (hx.lengthC.trans h.lower_grid)
    (h.axis_bounds (a:=Seven.highBits) (by decide) (by decide)).2
  rw [← pow_add] at e
  exact e

private theorem change_base (out y i : ℕ) {x z : ℕ}
    (he : x ≤ z^i) (hx : out = x) (hz : y = z) : out ≤ y^i := hx.symm ▸ hz.symm ▸ he

private theorem high_eq (p m a n : ℕ) :
    high p m a n = Size.high m (a*Dims.outer p m a n) := rfl

private theorem size_eq (x : Instance) (p m a n : ℕ) :
    size x p m a n = x.c * p^Size.high m (a*Dims.outer p m a n) :=
  congrArg (fun t : ℕ => x.c*p^t) (high_eq p m a n)

theorem size_power (cfg : Dims.Settings κ p m a) (hn : Dims.cutoff κ p m a ≤ n)
    {x : Instance} (hx : Admissible x n κ g) : size x p m a n ≤ Size.level p m (a*Dims.outer p m a n) ^ Seven.memBits := by
  have g := card_power (Dims.large_fit cfg hn) hx
  have e := change_base (size x p m a n) (Size.level p m (a*Dims.outer p m a n)) Seven.memBits g
    (size_eq x p m a n) rfl
  exact e

private theorem add_bit {x y a b i : ℕ} (h : x ≤ y^i) (hp : 0 < y) (l : a ≤ b*y) :
    (x+1)*a ≤ 2*b*y^(i+1) := by
  have e : x+1 ≤ 2*y^i := by have := Nat.pow_pos hp (n:=i);omega
  apply (Nat.mul_le_mul e l).trans_eq
  rw [pow_succ,mul_mul_mul_comm]

theorem size_charge (cfg : Dims.Settings κ p m a) (hn : Dims.cutoff κ p m a ≤ n)
    {x : Instance} (hx : Admissible x n κ g) (j : ℕ) :
    charge n (size x p m a n) j ≤ (2*Dims.factor j)*Size.level p m (a*Dims.outer p m a n)^(Seven.memBits+1) :=
  add_bit (i:=Seven.memBits) (y:=Size.level p m (a*Dims.outer p m a n)) (size_power cfg hn hx) (Nat.zero_lt_of_lt (Dims.large_fit cfg hn).level_gt)
    ((Dims.large_fit cfg hn).width_le j)

end BOne.Bins
