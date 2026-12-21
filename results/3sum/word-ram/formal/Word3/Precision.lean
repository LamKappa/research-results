import Word3.Sizing
import Word3.Selected
import Word3.Dimensions

/-! The prime and the radix of the original expansion precede all
projection dimensions. Each unspecified constant below is an integer. -/
namespace Word3.Scale

def spacing (κ : ℕ) := precision * (κ+2)
def base (κ : ℕ) := 2 ^ spacing κ
def internal (κ n : ℕ) := Nat.log (base κ) (4*n^κ)
abbrev order := 3*reserve

structure Settings (κ p m a : ℕ) : Prop where
  κpos : 0 < κ
  big : 4*base κ < p
  psize : 512 ≤ p
  mpos : 0 < m
  rounded : Dims.loss p ≤ m
  chosen : 0 < a

variable {κ p m a n v z : ℕ}

theorem base_ge (κ : ℕ) : 2 ≤ base κ :=
  Nat.one_lt_pow (Nat.mul_ne_zero (by decide : precision ≠ 0) (by omega)) (by decide)

theorem prime (κ : ℕ) : ∃ p : ℕ, Nat.Prime p ∧ 4*base κ < p ∧ 512 ≤ p := by
  obtain ⟨p,h,hp⟩ := Nat.exists_infinite_primes (4*base κ+512)
  exact ⟨p,hp,by omega,by omega⟩

theorem Settings.block (cfg : Settings κ p m a) : LargeBlock p m := by
  have hp := cfg.psize
  have h1 := Dims.cover_loss p
  have h2 := Nat.pow_le_pow_right (show 0 < p by omega) (by decide : 1 ≤ 4)
  rw [pow_one] at h2
  have q := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) cfg.rounded
  exact ⟨hp,cfg.mpos,h2.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans (h1.trans q))⟩

theorem Settings.minP (cfg : Settings κ p m a) : 2^precision ≤ p := by
  have h : precision ≤ spacing κ := by
    unfold spacing
    exact Nat.le_mul_of_pos_right _ (by omega)
  have h1 : 2^precision ≤ base κ := Nat.pow_le_pow_right (by decide) h
  exact h1.trans ((Nat.le_mul_of_pos_left _ (by decide)).trans cfg.big.le)

theorem Settings.axis (cfg : Settings κ p m a) {t : ℕ} (ht : t ≤ precision) :
    len p m t ≤ m := by
  have hp := cfg.psize
  apply (Nat.clog_le_iff_le_pow (by omega : 1 < p)).mpr
  rw [pow_mul]
  exact Nat.pow_le_pow_left ((Nat.pow_le_pow_right (by decide) ht).trans cfg.minP) _

theorem Settings.overhead (cfg : Settings κ p m a) : Dims.extra p (25*m) ≤ 3*m := by
  have h₁ : Dims.aLen p (25*m) = len p m Tag := by
    unfold Dims.aLen len
    rw [show 39328*(25*m) = Tag*m by unfold Tag; omega]
  have h₂ : Dims.bLen p (25*m) = len p m Rest := by
    unfold Dims.bLen len
    rw [show 143200*(25*m) = Rest*m by unfold Rest; omega]
  have h₃ := cfg.axis (by decide : Tag ≤ precision)
  have h₄ := cfg.axis (by decide : Rest ≤ precision)
  unfold Dims.extra
  rw [h₁,h₂]
  have := cfg.rounded
  omega

theorem digit_limits (κ : ℕ) (hn : 1 < n) :
    base κ ^ internal κ n ≤ 4*n^κ ∧ 4*n^κ < base κ ^ (internal κ n + 1) ∧
      4*n^κ ≤ n^(κ+2) := by
  have h := Nat.pow_pos (Nat.zero_lt_of_lt hn) (n := κ)
  refine ⟨Nat.pow_log_le_self _ (by omega),Nat.lt_pow_succ_log_self (base_ge κ) _,?_⟩
  rw [pow_add,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)

theorem carries (κ : ℕ) (hn : 1 < n) (hf : Fits (unit m a) n (root m a v)) :
    2^internal κ n ≤ root m a v := by
  obtain ⟨hb,_,ht⟩ := digit_limits κ hn
  have h := (hb.trans ht).trans (Nat.pow_le_pow_left hf.enough (κ+2))
  rw [base,spacing,Nat.mul_comm precision,←pow_mul,←pow_mul] at h
  have he : (2^internal κ n)^(precision*(κ+2)) ≤ root m a v ^ (reserve*(κ+2)) := by
    rw [←pow_mul,Nat.mul_comm (internal κ n),Nat.mul_comm precision]
    exact h
  apply (Nat.pow_le_pow_iff_left (show precision*(κ+2) ≠ 0 from Nat.mul_ne_zero
    (by decide) (by omega))).mp
  exact he.trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hf.positive)
    (Nat.mul_le_mul_right _ (by decide : reserve ≤ precision)))

end Word3.Scale
