import BOne.RankToRAM

/-! Round one millionth of an input bit length up to a whole digit.
This gives computable integral reset lengths even when a child run
is specified by an existential workspace bound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}

namespace Budget
abbrev unit := 1000000
abbrev time := 1815797
abbrev space := 1628824
def units (n : ℕ) := Nat.clog 2 (n+4)
def many (n : ℕ) := units n / unit + 1
def size (n : ℕ) := 2^many n

theorem two (n : ℕ) : 2 ≤ size n :=
  Nat.le_self_pow (Nat.succ_ne_zero _) _

theorem lower (n : ℕ) : n+4 ≤ size n ^ unit := by
  have h : units n ≤ many n*unit := by unfold many unit;omega
  rw [size,←pow_mul]
  exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) h)

theorem upper (n : ℕ) : size n ^ unit ≤ 2^unit * (2*(2*(n+2))) := by
  have h : many n*unit ≤ unit+units n := by unfold many unit;omega
  have u : 2^units n ≤ 2*(n+4) := by
    have e := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < n+4)
    have p : 0 < units n := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < n+4)
    have k : 2^(units n-1) < n+4 := e
    calc
      _ = 2^(units n-1+1) := congrArg (fun j : ℕ => 2^j) (by omega)
      _ = 2*2^(units n-1) := pow_succ' _ _
      _ ≤ _ := Nat.mul_le_mul_left _ k.le
  rw [size,←pow_mul]
  apply (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (u.trans (Nat.mul_le_mul_left _ (by omega)))

theorem dominate {n t b u : ℕ} (h : t^unit ≤ b*(n+2+2)^u) :
    t ≤ b*size n^u := by
  apply (Nat.pow_le_pow_iff_left (by decide : unit ≠ 0)).mp
  rw [mul_pow,←pow_mul,Nat.mul_comm u,pow_mul]
  exact h.trans (Nat.mul_le_mul (Nat.le_self_pow (by decide) b)
    (Nat.pow_le_pow_left (lower n) _))

theorem padded {n : ℕ} {u : ℕ} (h : unit ≤ u) : n+4 ≤ size n^u :=
  (lower n).trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt (two n)) h)

theorem read {X : Type} {C : Context X} {n : X → ℕ} (h : NatFast C n) :
    NatFast C (fun x => size (n x)) := by
  have a := Width.clog (h.add (.const C 4)) (by decide : 2 ≤ 2)
  have b : Width C (fun x => units (n x) / unit) :=
    ⟨a.read.div (.const C unit),a.short.of_le fun _ => Nat.div_le_self ..⟩
  exact (b.add (.const C 1)).capacity 2

end Budget
end BOne.Single
