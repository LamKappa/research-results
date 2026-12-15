import Evidence.ControlBound
import Evidence.Prescribed

/-!
Cost convention. The bound is in the abstract bit charges of Control.run.
Control.front_exact and Control.front_paid include the unnormalized input
addresses. The record constructors use the tape implementations proved
correct by Control.Scalar.arithmetic_ok, guarded_ok and bitTape_ok.
For a length charge S the individual bit-tape bounds are at most
512 (S+1)^2 for a binary or guarded gate and 4096 (S+1)^2 for a digit.
The cubic record charge allows a sum of a linear number of such gates
up to a fixed scale factor. For the prescribed product, PrimeWord.ap_exact
charges at most 512 W^2 for an ordinary arithmetic gate on W-bit operands.
The universal simulation constants, including 512, are external to Afee.
This statement does not give a cycle count for a particular bit processor.
-/

namespace MinPlus
open RealT4
noncomputable section

namespace Charged

theorem A_cost (n z : Nat) :
    n * (10^20*(z+10)^5) + (z+10)^2 * Afee n ((z+2)*3) ≤
      n * slack (4*n)^5 * (10^21*(z+10)^6) := by
  let r := n * slack (4*n)^5
  have hn : n ≤ r := Nat.le_mul_of_pos_right _ (Nat.pow_pos (slack_pos _))
  have hz : (z+10)^5 ≤ (z+10)^6 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  have ha : ((z+2)*3+1)^4 ≤ (3*(z+10))^4 :=
    Nat.pow_le_pow_left (by omega) 4
  calc
    _ ≤ r * (10^20*(z+10)^6) +
        (z+10)^2 * (10^11*n*slack (4*n)^5*(3*(z+10))^4) :=
      Nat.add_le_add (Nat.mul_le_mul hn (Nat.mul_le_mul_left _ hz))
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
    _ = r * ((10^20+8100000000000)*(z+10)^6) := by unfold r; ring
    _ ≤ _ := Nat.mul_le_mul_left r (Nat.mul_le_mul_right _ (by decide))

theorem B_cost (n z K d : Nat) :
    n * (10^20*(z+10)^5) + (z+10)^2 * (n * ((z+2)*3 + K)^d) ≤
      n*((10^20+3^d)*(z+K+10)^(d+5)) := by
  let t := z+K+10
  have ht : 0 < t := by unfold t; omega
  have hw : z+10 ≤ t := by unfold t; omega
  have h₁ : (z+10)^5 ≤ t^(d+5) := (Nat.pow_le_pow_left hw _).trans
    (Nat.pow_le_pow_right ht (by omega))
  have h₂ : ((z+2)*3 + K)^d ≤ (3*t)^d := Nat.pow_le_pow_left (by unfold t; omega) d
  have h₃ : t^(d+2) ≤ t^(d+5) := Nat.pow_le_pow_right ht (by omega)
  calc
    _ ≤ n * (10^20*t^(d+5)) + t^2 * (n * (3*t)^d) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁))
        (Nat.mul_le_mul (Nat.pow_le_pow_left hw _) (Nat.mul_le_mul_left _ h₂))
    _ = n * (10^20*t^(d+5)) + n * (3^d * t^(d+2)) := by rw [mul_pow,pow_add t d 2]; ring
    _ ≤ n * (10^20*t^(d+5)) + n * (3^d * t^(d+5)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₃)) _
    _ = _ := by unfold t; ring

/-- Generic lifting from a product routine. The whole program uses the
engine supplied here, including all of its charges. -/
theorem lifted {e : Control.Engine} {K d : Nat}
    (h : Control.Contract e (fun n u => n*(u+K)^d)) (a b : List Wire.Word) :
    let L := a.length+b.length
    let z := Wire.B a b
    (Control.run e a b).val = (Wire.machine a b).val ∧
    Signed.Solved (a.map Wire.read) (b.map Wire.read)
      ((Control.run e a b).val.map Wire.unpack) ∧
    Rate.threeHalves L (Control.run e a b).cost (8*(10^20+3^d)*(z+K+10)^(d+5)) := by
  intro L z
  have hm : Control.Mono (fun n u => n*(u+K)^d) :=
    fun n u v huv => Nat.mul_le_mul_left n (Nat.pow_le_pow_left (by omega : u+K ≤ v+K) _)
  obtain ⟨hv,hs,hc⟩ := Control.solve h hm a b
  refine ⟨hv,hs,?_⟩
  rw [Nat.mul_assoc 8]
  exact Rate.transfer (hc.trans (B_cost _ _ _ _))

end Charged

/-- All signs, leading zeros, input lengths and ties. -/
theorem TheoremA (a b : List Wire.Word) :
    let L := a.length+b.length
    let z := Wire.B a b
    (Control.run Charged.base a b).val = (Wire.machine a b).val ∧
    Signed.Solved (a.map Wire.read) (b.map Wire.read)
      ((Control.run Charged.base a b).val.map Wire.unpack) ∧
    Rate.threeHalves L (Control.run Charged.base a b).cost
      (8*2^(30*Rate.exponent L)*10^21*(z+10)^6) := by
  intro L z
  obtain ⟨hv,hs,hc⟩ := Control.solve Charged.A_contract Charged.Afee_mono a b
  refine ⟨hv,hs,?_⟩
  rw [Nat.mul_assoc (8*2^(30*Rate.exponent L))]
  exact Rate.transferA (hc.trans (Charged.A_cost _ _))

end
end MinPlus
