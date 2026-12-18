import RP.SF85.MatrixGrid
import RP.SF85.Sparse

/-! Binary input and a bound on the reduced numerator and denominator.
Only proofs use the large common denominator. -/
namespace R85
open Finset

def Fits (b : ℕ) (x : ℚ) := x.den ≤ 2^b ∧ x.num.natAbs ≤ 2^b

theorem Narrow.fits {B : ℚ} {d r s : ℕ} {x : ℚ} (h : Narrow d B x)
    (hd : 0 < d) (hd' : d ≤ 2^r) (hb : B ≤ (2:ℚ)^s) : Fits (s+r) x := by
  unfold Fits
  have hx := h.exact.num hd (b:=2^s) (h.norm.trans (by simpa using hb))
  rw [pow_add]
  exact ⟨(Nat.le_of_dvd hd (h.exact.den hd)).trans
    (hd'.trans (by simpa using Nat.mul_le_mul_right (2^r) (Nat.one_le_pow s 2 (by decide)))),
    hx.trans (Nat.mul_le_mul_left _ hd')⟩

namespace Orders
def gridBits (m U b : ℕ) := b+m+138+widthOf U+65

theorem sheet_bits (V E : Type) [Fintype V] [Fintype E] {d b : ℕ} (h : d ≤ 2^b) :
    sheet V E d * layer ≤ 2^gridBits (Fintype.card E) (gridMax V E) b := by
  unfold gridBits
  simp only [pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ h)
    (by decide : 100000*rateDen ≤ 2^138)) ((width_iff ..).mp le_rfl)) (by decide : layer ≤ 2^65)
end Orders

namespace Input.Instance
variable {n : ℕ} (a : Instance n)

def denom := ∏ i : a.ID, ((a.edges.get i).pred+1)
def numBits := ∑ i : a.ID, widthOf (a.edges.get i).num
def denBits := ∑ i : a.ID, widthOf ((a.edges.get i).pred+1)

theorem denom_pos : 0 < a.denom :=
  prod_pos fun _ _ => Nat.succ_pos _

theorem denom_bound : a.denom ≤ 2^a.denBits := by
  unfold denBits denom
  rw [← Finset.prod_pow_eq_pow_sum]
  apply prod_le_prod
  intro i _
  exact (width_iff ..).mp le_rfl

theorem grid_price (i : a.ID) : OnGrid a.denom (a.core.cost i) := by
  have hi : (a.edges.get i).pred+1 ∣ a.denom := dvd_prod_of_mem
    (fun j => (a.edges.get j).pred+1) (mem_univ i)
  apply OnGrid.lift _ hi
  change OnGrid _ (amount _ _)
  simpa only [one_mul,amount] using
    (OnGrid.nat 1 (a.edges.get i).num).divide ((a.edges.get i).pred+1)

theorem cost_bound (i : a.ID) : a.core.cost i ≤ 2^a.numBits := by
  have h1 : (a.edges.get i).num ≤ 2^a.numBits := by
    apply (width_iff ..).mp
    exact single_le_sum (f:=fun i => widthOf (a.edges.get i).num)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  have h2 : 1 ≤ (((a.edges.get i).pred+1:ℕ):ℚ) :=
    by exact_mod_cast (Nat.succ_pos _)
  exact (div_le_self (Nat.cast_nonneg _) h2).trans (by exact_mod_cast h1)

theorem bill_bound : a.core.bill univ ≤ 2^(a.numBits+a.edges.length) := by
  have he := sum_le_sum (s:=univ) (fun i _ => a.cost_bound i)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at he
  refine he.trans ?_
  rw [pow_add,mul_comm]
  have h : (a.edges.length:ℚ) ≤ 2^a.edges.length := by
    exact_mod_cast (Nat.lt_pow_self (n:=a.edges.length) (a:=2) (by decide)).le
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem constant_bound : 8*(1+a.core.bill univ) ≤ 2^(a.numBits+a.edges.length+4) := by
  have hp : (1:ℚ) ≤ 2^(a.numBits+a.edges.length) := one_le_pow₀ (by norm_num)
  rw [pow_add _ _ 4]
  linarith only [a.bill_bound,hp]
end Input.Instance
end R85
