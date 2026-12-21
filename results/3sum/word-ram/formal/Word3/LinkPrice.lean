import Word3.LinkSystem

/-! Prices for the physical probe and weighted panel programs.
The exponents of the logarithmic factors depend only on the compiled code. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1700
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 480000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W U κ k : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

private theorem amount_le {z i j : ℕ} (hz : 0 < z) (h : i ≤ j) : z^i ≤ z^j :=
  Nat.pow_le_pow_right hz h

theorem probe_charge {e z n : ℕ} (hz : 0 < z) :
    Task.ticks n z e ≤ Ram.charge n (z^29369640) (e+191+1) := by
  have hz' := amount_le hz (by decide : 29369407 ≤ 29369640)
  have h₀ := Nat.mul_le_mul_right (Ram.bits n^e) (Nat.add_le_add_right hz' 1)
  exact Ram.charge.extra (n:=n) (k:=e) (l:=z^29369640) h₀ 191

private theorem write_bound {a b work c : ℕ} (hc : 1 ≤ c) (ha : work ≤ a)
    (hb : 2000*c ≤ b) :
    Host.writeTime work c + 208 ≤ (a+1)*b := by
  have u : 32*c+412+208 ≤ b := by omega
  have v : 565+32*(c+17) ≤ b := by omega
  have q := Nat.mul_le_mul v ha
  rw [Nat.mul_comm b] at q
  rw [Nat.succ_mul]
  unfold Host.writeTime
  omega

theorem correction_charge {e z n : ℕ} (hz : 0 < z) :
    Sheet.ticks n z e ≤ Ram.charge n (z^29369640) (2000+e) := by
  have hz' := amount_le hz (by decide : 29369406 ≤ 29369640)
  have ht : 1 ≤ (Ram.bits n)^e := Nat.one_le_pow _ _ (Nat.zero_lt_of_lt (bits_two n))
  have hb : 2000*(Ram.bits n)^e ≤ (Ram.bits n)^(2000+e) :=
    times_bound (Ram.fixed (bits_two n) 2000) le_rfl
  exact write_bound ht hz' hb

namespace Platform
variable (A : Platform T W U)
def clock := A.dense.power+(2000+A.correction.need)+1+39+1

theorem time_le {z : ℕ} (n : ℕ) (hz : 0 < z) :
    A.time n z ≤ Ram.charge n (z^29369640) A.clock :=
  Ram.charge.extra (Ram.charge.plus le_rfl (correction_charge hz)) _

end Platform
end Word3.Probe.Link.Launch

