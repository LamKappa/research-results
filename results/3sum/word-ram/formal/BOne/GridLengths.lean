import BOne.FullResult

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.GridLemma
open Word3 Word3.Ram BOne.Seven

/-! The fixed stride of the inner algorithm allows every positive
multiple. The auxiliary n in the depth identity is a witness to the
rounding formula. It is not an input of this grid problem. -/

theorem attain {z q : ℕ} (hq : 0 < q) (hz : 2^q ≤ z) (u : ℕ) :
    ∃ n : ℕ, Nat.clog z (n^q) = u := by
  have h0 : 1 < 2^q := Nat.one_lt_pow hq.ne' (by decide)
  have h1 := h0.trans_le hz
  cases u with
  | zero => exact ⟨1,by simp⟩
  | succ u =>
    let v := Nat.clog (2^q) (z^u+1)
    have hz' : 1 < z^u+1 := Nat.succ_lt_succ (Nat.pow_pos (by omega))
    have hv : 0 < v := Nat.clog_pos h0 hz'
    have h2 : u < Nat.clog z ((2^q)^v) :=
      (Nat.lt_clog_iff_pow_lt h1).mpr (Nat.le_pow_clog h0 _)
    have h3 : (2^q)^v ≤ z^(u+1) := by
      have hl : (2^q)^v.pred < z^u+1 := Nat.pow_pred_clog_lt_self h0 hz'
      calc
        _ = (2^q)^v.pred*2^q := by rw [←pow_succ,show v.pred+1=v from Nat.succ_pred_eq_of_pos hv]
        _ ≤ z^u*z := Nat.mul_le_mul (Nat.le_of_lt_succ hl) hz
        _ = _ := (pow_succ ..).symm
    refine ⟨2^v,?_⟩
    rw [←pow_mul, Nat.mul_comm v, pow_mul]
    exact le_antisymm (Nat.clog_le_of_le_pow h3) h2

variable {κ p m J b w s : ℕ} [Fact p.Prime] {T : Size.Parameters κ p m J b}
omit [Fact p.Prime] in
theorem grid_min (hp : p.Prime) (hm : 0 < m) (hs : 0 < s) :
    2^s ≤ Size.largest p m s ∧ 4 ≤ Size.largest p m s := by
  have h : 2 ≤ unit*m := (by decide : 2 ≤ unit).trans (Nat.le_mul_of_pos_right _ hm)
  have he : s ≤ unit*m*s := Nat.le_mul_of_pos_left _ (by omega)
  have hc : 2 ≤ unit*m*s := h.trans (Nat.le_mul_of_pos_right _ hs)
  have h1 := Nat.pow_le_pow_left hp.two_le (unit*m*s)
  exact ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) he).trans h1,
    (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans h1⟩

theorem attain_large {q z : ℕ} (hq : 0 < q) (hz : 4 ≤ z) (u : ℕ) :
    ∃ n, Nat.clog (z^q) (n^(q+1))=u := by
  apply attain (Nat.succ_pos _)
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) (show q+1 ≤ 2*q by omega)).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left hz _

theorem all_depths (A : Size.Plan T) (hs : A.stride ∣ s) :
    ∃ n, s=A.depth n := by
  obtain ⟨u,rfl⟩ := hs
  have h := (grid_min (Fact.out : p.Prime) T.positive A.stride_pos).2
  have hq : 0 < Size.invSlack := by have := Size.constants.1;omega
  obtain ⟨n,hn⟩ := attain_large hq h u
  exact ⟨n,by rw [A.aligned,Size.blocks,hn]⟩

end BOne.GridLemma
