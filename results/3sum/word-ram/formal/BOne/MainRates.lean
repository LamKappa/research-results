import BOne.MainFinish

/- Adapted from Word3/MainRates.lean in W1 for the B1 integer design. -/

/-! Uniform bounds on the whole archived sweep, its final transfer and
the zero-start preparation. The descending generator multiplies by the
number of carry words. No carry history is charged a second time. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
variable (u : Input T w N K) (x : BOne.Setup.Data T w)

private theorem charge_sum {r z c : ℕ} (hr : r ≤ z) (hc : 1 ≤ c) (hz : 1 ≤ z) :
    r*(8*c+1)+c ≤ 10*(c*z) := by
  have a := Nat.mul_le_mul hr (by omega : 8*c+1 ≤ 9*c)
  have b := Nat.le_mul_of_pos_right c hz
  rw [show z*(9*c) = 9*(c*z) by ring] at a
  omega

theorem account : expense u ≤ 10*u.x.z^(tick+1) := by
  rw [pow_succ]
  exact charge_sum (carry_bound u.x) (Nat.one_le_pow _ _ u.x.positive) u.x.positive

def overhead (e : ℕ) := 11*BOne.Dims.factor e
def setupCharge (e : ℕ) := 2*BOne.Dims.factor e

private theorem raise_bound {b a c r v : ℕ} (hb : 0 < b) (h : r ≤ c*b^a) (e : a ≤ v) :
    r ≤ c*b^v :=
  h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb e))

theorem whole (e : ℕ) :
    charge u.x.n (expense u) e ≤ overhead e * u.x.z^BOne.Size.billTime :=
  raise_bound u.x.positive (u.x.fitted.charge (account u) e)
    (by decide : tick+1+1 ≤ BOne.Size.billTime)

theorem setup (e : ℕ) :
    charge x.n x.n e ≤ setupCharge e * x.z^BOne.Size.billTime := by
  have h : x.n ≤ 1*x.z^tick := (big_time x).trans (Nat.one_mul _).symm.le
  exact raise_bound x.positive (x.fitted.charge h e) (by decide : tick+1 ≤ BOne.Size.billTime)

theorem peak : volume u.x ≤ 11*u.x.z^BOne.Size.billSpace :=
  raise_bound u.x.positive (a:=arena) (volume_small u.x u.core) (by decide : arena ≤ BOne.Size.billSpace)

theorem total_space : unit x ≤ volume x :=
  (Nat.le_add_left _ (Setup.ranks x)).trans
    ((pos x).le.trans (before_end x 1 (by decide)))

theorem enough : 2 ≤ volume x ∧ 4*x.inst.c ≤ volume x := by
  have a := total_space x
  have b := gap x
  have c := x.ok.lengthC
  have d := two x
  omega

def uniform (i e : ℕ) := setupCharge i+overhead e+1

private theorem sum_bounds {a b i e z q : ℕ} (hz : 0 < z) (h : a ≤ i*z^q) (g : b ≤ e*z^q) :
    a+b+1 ≤ (i+e+1)*z^q := by
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add h g) (Nat.one_le_pow _ _ hz)

theorem combined (i e : ℕ) {a b : ℕ} (h : a ≤ charge u.x.n u.x.n i)
    (g : b ≤ charge u.x.n (expense u) e) :
    a+b+1 ≤ uniform i e*u.x.z^BOne.Size.billTime := by
  exact sum_bounds u.x.positive (h.trans (setup u.x i)) (g.trans (whole u e))

end BOne.Main
