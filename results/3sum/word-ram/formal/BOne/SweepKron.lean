import Word3.KronAlgebra
import Word3.ZeroBounds

/-! A second implementation of the square integer transform.
Every pass replaces one identity factor by the desired matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace BOne.Mix
open Word3 Word3.Kron Finset
variable {r d : ℕ} (M : Mat r) (v : Vec r d)

def entryAt (p : ℕ) (x y : Index r d) (j : Fin d) :=
  if p ≤ j.val then M (x j) (y j) else if x j = y j then (1:ℤ) else 0

def partialAt (p : ℕ) (x : Index r d) : ℤ :=
  ∑ y, (∏ j, entryAt M p x y j) * v y

theorem initial (x : Index r d) : partialAt M v d x = v x := by
  unfold partialAt
  rw [sum_eq_single x]
  · have t (j : Fin d) : entryAt M d x x j = 1 :=
      by simp [entryAt,Nat.not_le.mpr j.isLt]
    simp [t]
  · intro y _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h.symm
    rw [prod_eq_zero (mem_univ i) (by simp [entryAt,Nat.not_le.mpr i.isLt,hi]), zero_mul]
  · simp

theorem final (x : Index r d) : partialAt M v 0 x = action M v x := by
  simp [partialAt,entryAt,action,coeff]

theorem off (x y : Index r d) (i : Fin d) (j : Fin r) (h : j ≠ y i) :
    (∏ k, entryAt M (i.val+1) (Function.update x i j) y k) = 0 := by
  exact prod_eq_zero (mem_univ i) (by simp [entryAt,h])

theorem diagonal (x y : Index r d) (i : Fin d) :
    (∏ k, entryAt M i.val x y k) =
      M (x i) (y i) * ∏ k, entryAt M (i.val+1) (Function.update x i (y i)) y k := by
  rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase _
    (entryAt M (i.val+1) (Function.update x i (y i)) y) (mem_univ i)]
  have hu : entryAt M (i.val+1) (Function.update x i (y i)) y i = 1 := by simp [entryAt]
  rw [hu,one_mul,show entryAt M i.val x y i = M (x i) (y i) by simp [entryAt]]
  congr 1
  apply prod_congr rfl
  intro k hk
  have ne := (mem_erase.mp hk).1
  have eq : k.val ≠ i.val := fun e => ne (Fin.ext e)
  simp [entryAt, Function.update_of_ne ne,show (i.val ≤ k.val) ↔ i.val+1 ≤ k.val by omega]

theorem recur (x : Index r d) (i : Fin d) :
    partialAt M v i.val x = ∑ j, M (x i) j *
      partialAt M v (i.val+1) (Function.update x i j) := by
  unfold partialAt
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [sum_eq_single (y i)]
  · rw [diagonal M x y i, mul_assoc]
  · intro j _ h
    rw [off M x y i j h,zero_mul,mul_zero]
  · simp

def height {r : ℕ} (M : Mat r) := (univ.sup fun a => univ.sup fun b => (M a b).natAbs)+1

theorem bounded {K : ℕ} (h : ∀ y, (v y).natAbs ≤ K) (p : ℕ) (x : Index r d) :
    (partialAt M v p x).natAbs ≤ r^d * (height M ^ d * K) := by
  unfold partialAt
  apply (Zero.sum_bound (C:=height M ^ d * K) (by
    intro y _
    rw [Int.natAbs_mul]
    apply Nat.mul_le_mul _ (h y)
    apply (Zero.prod_bound (C:=height M) (by
      intro j _
      unfold entryAt
      split
      · unfold height
        apply Nat.le_succ_of_le
        exact le_sup_of_le (mem_univ (x j)) (le_sup (f:=fun b => (M (x j) b).natAbs) (mem_univ (y j)))
      · split
        · exact Nat.succ_pos _
        · exact Nat.zero_le _)).trans
    simp)).trans
  simp [Index]

end BOne.Mix
