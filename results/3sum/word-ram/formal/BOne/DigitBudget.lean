import BOne.Projection

/-! Uniform bases and the actual number of internal carry masks. -/
set_option autoImplicit false
namespace BOne.Size
open Seven Word3
variable {κ p m s n w q B r k d a : ℕ}

def radix (κ r : ℕ) := 2^((κ+2)*r)
def places (B κ n : ℕ) := Nat.log B (4*n^κ)

theorem radix_ge (κ : ℕ) (hr : 0 < r) : 2 ≤ radix κ r :=
  Nat.le_self_pow (Nat.mul_pos (by omega) hr).ne' _

theorem positions (hb : 2 ≤ B) (hn : 1 < n) (κ : ℕ) :
    B^(places B κ n) ≤ 4*n^κ ∧ 4*n^κ < B^(places B κ n+1) ∧ 4*n^κ ≤ n^(κ+2) := by
  have h := Nat.pow_pos (Nat.zero_lt_of_lt hn) (n:=κ)
  refine ⟨Nat.pow_log_le_self _ (by omega),Nat.lt_pow_succ_log_self hb _,?_⟩
  rw [pow_add,mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)

theorem carry_bound (hk : B = radix κ r) (h : B^d ≤ 4*n^κ) (hn : 1 < n) :
    (2^d)^r ≤ n := by
  have he : 4*n^κ ≤ n^(κ+2) := by
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 2)
  apply (Nat.pow_le_pow_iff_left (show κ+2 ≠ 0 by omega)).mp
  apply le_trans _ (h.trans he)
  rw [hk,radix,←pow_mul,←pow_mul,←pow_mul]
  exact le_of_eq (congrArg (fun x => (2:ℕ)^x) (by ring))

theorem width_bound (hb : 2 ≤ B) (h : B^d ≤ 4*n^κ) (hn : 1 < n) :
    d+1 ≤ (κ+2)*((n+2).log2+1) := by
  have h₀ := (Nat.pow_le_pow_left hb _).trans (h.trans (positions hb hn κ).2.2)
  have h₁ : n < 2^((n+2).log2+1) :=
    lt_trans (by omega : n < n+2) ((Nat.log2_lt (by omega : n+2 ≠ 0)).mp (Nat.lt_succ_self _))
  have e := h₀.trans_lt (Nat.pow_lt_pow_left h₁ (by omega : κ+2 ≠ 0))
  rw [←pow_mul,Nat.mul_comm _ (κ+2)] at e
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp e

def threshold (p κ m a q k : ℕ) :=
  max 2 (max (largest p m a ^ q) (Rank.digitThreshold κ k))

theorem prepared [Fact p.Prime] (hp : 1000000000 ≤ digits p)
    (hB : 2 ≤ B) (hb : 4*B < p) (hκ : 0 < κ)
    (hq : 1000000000 ≤ q) (hr : 7*q ≤ k) (hm : 0 < m) (ha : 0 < a)
    (h : threshold p κ m a q k ≤ n)
    {x : Instance} (hx : Admissible x n κ w) :
    Input x p m (blocks p m a q n) q n k B κ (places B κ n) w := by
  unfold threshold at h
  have hn : 1 < n := by omega
  obtain ⟨lo,hi,_⟩ := positions hB hn κ
  exact ⟨round (Fact.out : p.Prime) (by omega) hq hm ha hn (by omega),hx,hκ,
    hB,hb,lo,hi,hr,by omega⟩

theorem concrete :
    1000000000 ≤ (10:ℕ)^84 ∧ 7*10^84 ≤ (10:ℕ)^85 ∧ 0 < (10:ℕ)^95 := by decide

namespace Fits
variable (h : Fits p m s q n)
include h
theorem carry_le (hbase : B = radix κ r) (hd : B^d ≤ 4*n^κ) (hr : unit ≤ r) :
    2^d ≤ level p m s := by
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt (Nat.lt_of_lt_of_le
    (by decide : 0 < unit) hr))).mp
  exact (carry_bound hbase hd h.npos).trans (h.lower_grid.trans
    (Nat.pow_le_pow_right (Nat.zero_lt_of_lt h.level_gt) hr))

theorem front_tax :
    8^(high m s + (middle m s + rest m s)) ≤ level p m s := by
  have hm : 3*(highBits+(siteBits+siteBits)) ≤ digits p := le_trans (by decide) h.width
  rw [level]
  change (2^3)^(high m s + (middle m s+rest m s)) ≤ _
  rw [←pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  calc
    _ = 3*(highBits+(siteBits+siteBits))*(m*s) := by unfold high middle rest;ring
    _ ≤ digits p*(m*s) := Nat.mul_le_mul_right _ hm
    _ = _ := by unfold length; ring

end Fits
end BOne.Size
