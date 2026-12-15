import Evidence.PrimeGenerator

/-! One invocation supplies both the prime and the generator. The two
scans share the table. The output consists of two ordinary naturals. -/

namespace MinPlus.PrimeSetup
open RealT4

def run (r : ℕ) : Run (ℕ × ℕ) :=
  let m := max 2 r
  let n := 2*m
  let a := sieve n
  let p := modulus n m a.val
  let g := generator n p.val a.val
  ⟨(p.val,g.val),a.cost + p.cost + g.cost + tick n⟩

theorem correct (r : ℕ) :
    let p := (run r).val.1
    let g := (run r).val.2
    p.Prime ∧ Odd p ∧ max 2 r < p ∧ p ≤ 2*max 2 r ∧ g < p ∧
      IsPrimitiveRoot (g : ZMod p) (p-1) := by
  simp only [run]
  obtain ⟨hp,h₁,h₂⟩ := modulus_ok (le_max_left 2 r) rfl
  refine ⟨hp,hp.odd_of_ne_two (by omega),h₁,h₂,?_⟩
  exact generator_ok hp h₂

theorem short {r : ℕ} (hr : 0 < r) : (run r).val.1 ≤ 4*r := by
  have h : 2*max 2 r ≤ 4*r := by omega
  exact (correct r).2.2.2.1.trans h

private theorem scale {r n : ℕ} (hr : 0 < r) (hn : n ≤ 4*r) : bits n ≤ 3*bits r := by
  have hl := bits_pos r
  have ht : 4*r < 2^(bits r+2) := by
    rw [pow_add]; have := fits_bits r; omega
  have hs := bits_mono hn
  have hw := (Nat.log2_lt (show 4*r ≠ 0 by omega)).mpr ht
  change bits n ≤ (4*r).log2 + 1 at hs
  omega

private theorem tick_bound {r n : ℕ} (hr : 0 < r) (hn : n ≤ 4*r) (hn' : 1 ≤ n) :
    tick (n*n) ≤ (1024*bits r)^3 := by
  have hx := fits_bits n
  have ht : n*n < 2^(bits n+bits n) := by
    rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt hx hx
  have hb := (Nat.log2_lt (show n*n ≠ 0 by positivity)).mpr ht
  have h := scale hr hn
  have := bits_pos r
  unfold tick bits at *
  exact Nat.pow_le_pow_left (by omega) _

private theorem units_bound {r n p : ℕ} (hr : 0 < r) (hn : n ≤ 4*r) (hp : p ≤ n) :
    (bits n+6)*n + (2+(n+1)*2) + (4+p*((bits p+2)^2+3)) + 1 ≤
      256 * r * (bits r)^2 := by
  have hu := scale hr hn
  have hv := (bits_mono hp).trans hu
  have hb := bits_pos r
  have hz : 1 ≤ bits r ^ 2 := Nat.pow_pos hb
  have ht : bits r ≤ bits r ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hb
  have ha : bits n + 6 ≤ 9 * bits r ^ 2 := by omega
  have hc : (bits p + 2)^2 + 3 ≤ 28 * bits r ^ 2 := by
    have hs := Nat.pow_le_pow_left (show bits p + 2 ≤ 5 * bits r by omega) 2
    rw [mul_pow] at hs
    omega
  have h₁ := Nat.mul_le_mul ha hn
  have h₂ := Nat.mul_le_mul (hp.trans hn) hc
  have h₃ : r ≤ r * bits r ^ 2 := Nat.le_mul_of_pos_right _ hz
  nlinarith only [h₁,h₂,h₃,hr,hn]

theorem cost {r : ℕ} (hr : 0 < r) :
    (run r).cost ≤ 2^38 * r * (bits r)^5 := by
  let n := 2*max 2 r
  let p := (modulus n (max 2 r) (sieve n).val).val
  have hn : 1 ≤ n := by unfold n; omega
  have hu : n ≤ 4*r := by unfold n; omega
  obtain ⟨hp,_,hpn⟩ := modulus_ok (le_max_left 2 r) rfl
  have ht := tick_mono (Nat.le_mul_of_pos_left n hn)
  have h₁ := (sieve_cost hn).trans (Nat.mul_le_mul_left _ ht)
  have h₂ := (modulus_cost n (max 2 r) (sieve n).val).trans (Nat.mul_le_mul_left _ ht)
  have h₃ := generator_cost (n:=n) (p:=p) hp.one_lt hpn
  have h := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) h₃) ht
  apply h.trans
  rw [← Nat.add_mul,← Nat.add_mul,← Nat.succ_mul]
  exact (Nat.mul_le_mul (units_bound hr hu hpn) (tick_bound hr hu hn)).trans (le_of_eq (by ring))

end MinPlus.PrimeSetup
