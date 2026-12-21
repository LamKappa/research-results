import Word3.Precision
import Word3.Wiring

/-! Sizes and finite cutoffs for the chosen table and the rank scores.
No external condition on the input data is used. -/
namespace Word3.Scale
open Wiring

variable {p m a n v κ h : ℕ}

def cutoff (κ m a : ℕ) := max 2 (max ((unit m a ^ reserve)^reserve) (Rank.digitThreshold κ order))

theorem large_fit (cfg : Settings κ p m a) (hn : cutoff κ m a ≤ n) :
    Fits (unit m a) n (root m a (outer m a n)) := by
  have hm := cfg.mpos
  have ha := cfg.chosen
  have hu : 1 < unit m a := Nat.one_lt_pow (Nat.mul_ne_zero hm.ne' ha.ne') (by decide)
  unfold cutoff at hn
  exact fit hu (by omega) (by omega)

theorem size_ok (cfg : Settings κ p m a) (hn : cutoff κ m a ≤ n)
    {x : Instance} (hx : Admissible x n κ h) :
    let v := outer m a n
    Selected.Large p (internal κ n) (base κ) κ n h order
      (prefixRows p m*(a*v)) (bandRows p m*(a*v)) (tailRows p m*(a*v))
      (volume m a v) reserve x := by
  have h2 := large_fit cfg hn
  unfold cutoff at hn
  have hn' : 1 < n := by omega
  obtain ⟨hl,hu,_⟩ := digit_limits κ hn'
  exact ⟨hx,cfg.κpos,hn',base_ge _,cfg.big,hl,hu,dimensions cfg.block h2,
    le_rfl,by omega⟩

theorem digit_width (κ : ℕ) (hn : 1 < n) :
    internal κ n + 1 ≤ (κ+2)*((n+2).log2+1) := by
  obtain ⟨hl,_,hu⟩ := digit_limits κ hn
  have small : 2^internal κ n ≤ n^(κ+2) :=
    (Nat.pow_le_pow_left (base_ge _) _).trans (hl.trans hu)
  have hn' : n < 2^((n+2).log2+1) := by
    have h : n+2 < 2^((n+2).log2+1) :=
      (Nat.log2_lt (by omega : n+2 ≠ 0)).mp (by omega)
    omega
  have hpow := small.trans_lt (Nat.pow_lt_pow_left hn' (by omega : κ+2 ≠ 0))
  rw [←pow_mul, Nat.mul_comm _ (κ+2)] at hpow
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp hpow

theorem product_size (cfg : Settings κ p m a) (v : ℕ) :
    Rad p (25*m) a ^ v ≤ root m a v ^ 20379226 := by
  have h := cfg.overhead
  have hm := cfg.mpos
  unfold Rad Core.radix Format.width
  rw [←pow_mul,root_eq,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have e : 50948*(16*(25*m))+8*Dims.extra p (25*m)+2 ≤ 20379226*m := by omega
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e)).trans_eq (by ring)

theorem compact_size (cfg : Settings κ p m a) (v : ℕ) :
    Core.compact (16*(25*m)) (Dims.extra p (25*m)) ^ (a*v) ≤ root m a v ^ 20246409 := by
  have h := cfg.overhead
  unfold Core.compact
  rw [←pow_mul,root_eq,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have e : 50616*(16*(25*m))+3*Dims.extra p (25*m) ≤ 20246409*m := by omega
  exact (Nat.mul_le_mul_right _ e).trans_eq (by ring)

theorem fits_square {u z t : ℕ} (hv : Fits u n z) (ht : t ≤ (reserve-1)*2) :
    z^t ≤ (n+2)^2 := by
  have he := Nat.pow_le_pow_right (Nat.zero_lt_of_lt hv.positive) ht
  rw [pow_mul z (reserve-1)] at he
  exact he.trans (Nat.pow_le_pow_left (hv.large.trans (Nat.le_add_right _ _)) _)

theorem word_degree (hv : Fits (unit m a) n (root m a v)) (cfg : Settings κ p m a) :
    Rad p (25*m) a ^ v ≤ (n+2)^2 :=
  (product_size cfg v).trans (fits_square hv (by decide : 20379226 ≤ (reserve-1)*2))

end Word3.Scale
