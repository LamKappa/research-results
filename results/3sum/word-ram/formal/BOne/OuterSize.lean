import BOne.SoloScale
import BOne.SingleSend

/-! Workspace size including the dictionary, simultaneous arrays,
the fixed control region, and the destructive copy. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 2100000
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
namespace Outer
variable (A : Child κ w) (short : Bool)

def coefficient (K : ℕ) := K+121+15*(κ+6)*Budget.fee 0 1 + 2*A.cost

theorem space_expanded (x : V κ w) :
    space A x = x.K + 30*x.a.len + 81 + 10*x.n +
      15*(κ+6)*(x.a.len * width x.n) + 2*A.size x.n := by
  unfold space dest count Child.storage Child.endSpace Child.saved Child.maskSpace
    Child.pairSize Child.four Child.band Child.length Child.arena Child.gate inputWords
    Corrections.space Corrections.records Corrections.dim Dict.room Dict.size Dict.head
    Trie.Batch.span Trie.past Trie.edge
  ring

private theorem charge_linear {q n l K : ℕ} (h : n ≤ q) (p : 1 ≤ q) (g : l ≤ n) :
    K + 30*l + 81 + 10*n ≤ (K+121)*q := by
  have a := Nat.mul_le_mul_left K p
  rw [Nat.mul_one] at a
  rw [Nat.add_mul]
  omega

theorem space_paid (x : V κ w) :
    space A x ≤ coefficient A x.K * Budget.size x.n ^ Budget.space := by
  let z := Budget.size x.n
  have p : 0 < z := Nat.zero_lt_of_lt (Budget.two _)
  have u : x.a.len ≤ x.n := x.ok.lengthA
  have a : x.n ≤ z^Budget.space := (Nat.le_add_right _ 4).trans (Budget.active _)
  have l : x.a.len ≤ z^Budget.unit := u.trans ((Nat.le_add_right _ 4).trans (Budget.lower _))
  have y : x.a.len * width x.n ≤ Budget.fee 0 1 * z^Budget.space := by
    have h := Nat.mul_le_mul l (Budget.narrow x.n)
    change _ ≤ z^Budget.unit * (Budget.fee 0 1*z) at h
    rw [Nat.mul_left_comm,←pow_succ] at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p
      (by decide : Budget.unit+1 ≤ Budget.space)))
  rw [space_expanded,coefficient,Nat.add_mul,Nat.add_mul (x.K+121),Nat.mul_assoc 2,
    Nat.mul_assoc (15*(κ+6)),A.size_eq]
  exact Nat.add_le_add (Nat.add_le_add (charge_linear a (Nat.pow_pos p) u)
    (Nat.mul_le_mul_left _ y)) le_rfl

theorem word_limit (K : ℕ) : ∃ j, ∀ x : V κ w, x.K = K → space A x ≤ (x.n+2)^j := by
  have a : Bound id (fun n : ℕ => n+2) := ⟨1,by simp⟩
  have p : Bound id Budget.size := by
    have h := (Bound.const id (2^Budget.unit)).mul
      ((Bound.const id 2).mul ((Bound.const id 2).mul a))
    exact h.of_le (fun n => (Nat.le_self_pow (by decide : Budget.unit ≠ 0) _).trans
      (Budget.upper n))
  obtain ⟨j,h⟩ := (Bound.const id (coefficient A K)).mul (p.pow Budget.space)
  refine ⟨j,fun x hx => (space_paid A x).trans ?_⟩
  rw [hx]
  exact h _

end Outer
end BOne.Single
