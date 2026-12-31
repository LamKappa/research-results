import BOne.Shell
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Sort the layer indices, smallest first. Equivalently this sorts
the deficits in decreasing order. Consecutive rounds are dealt across
all output groups. We bound the difference of any two group totals. -/
namespace BOne.Round
open Shell Finset
set_option autoImplicit false

variable {J m : ℕ}

def deal (a : Shape J (J*m)) : (Fin m × Fin J) ≃ Fin (J*m) :=
  ((Equiv.prodComm _ _).trans finProdFinEquiv).trans (Tuple.sort a)

def group (a : Shape J (J*m)) (u : Fin m) : Shape J J :=
  fun i => a (deal a (u,i))

theorem earlier (a : Shape J (J*m)) (u v : Fin m) (i j : Fin J) (h : i < j) :
    gap (group a v j) ≤ gap (group a u i) := by
  have o : finProdFinEquiv (i,u) ≤ finProdFinEquiv (j,v) := by
    rw [Fin.le_def]
    change u.val + m*i.val ≤ v.val + m*j.val
    calc
      _ ≤ m + m*i.val := Nat.add_le_add_right u.isLt.le _
      _ = m*(i.val+1) := by ring
      _ ≤ m*j.val := Nat.mul_le_mul_left _ h
      _ ≤ _ := Nat.le_add_left _ _
  exact Nat.sub_le_sub_left (Tuple.monotone_sort a o) _

private theorem shift {k : ℕ} {a b : Fin (k+1) → ℕ}
    (h : ∀ i : Fin k, a i.succ ≤ b i.castSucc) {c : ℕ} (h0 : a 0 ≤ c) :
    (∑ i, a i) ≤ (∑ i, b i) + c := by
  rw [Fin.sum_univ_succ a,Fin.sum_univ_castSucc b]
  have hs := sum_le_sum (s:=univ) fun i _ => h i
  omega

theorem spread (a : Shape J (J*m)) (u v : Fin m) :
    degree (group a u) ≤ degree (group a v)+J := by
  cases J with
  | zero => simp [degree]
  | succ j =>
    apply shift (c:=j+1) (a:=fun i => gap (group a u i)) (b:=fun i => gap (group a v i))
    · intro i
      exact earlier a v u i.castSucc i.succ (by simp)
    · exact Nat.sub_le _ _

theorem total (a : Shape J (J*m)) :
    ∑ u, degree (group a u) = degree a := by
  unfold degree group
  rw [← Fintype.sum_prod_type' (fun i j => gap (a (deal a (i,j))))]
  exact Fintype.sum_equiv (deal a) _ _ (fun _ => rfl)

theorem balanced {b : ℕ} (hb : b ≤ J) (a : Shape J (J*m))
    (ha : coeff (b*(J*m)) a ≠ 0) (u : Fin m) :
    degree (group a u) ≤ (b+2)*J := by
  have ht := (layer_band (Nat.mul_le_mul_right _ hb) ha).2
  have he : m * degree (group a u) ≤ degree a + m*J := by
    have hx := sum_le_sum (s:=univ) (fun v _ => spread a u v)
    simpa only [sum_add_distrib,total,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] using hx
  apply Nat.le_of_mul_le_mul_left _ (Nat.zero_lt_of_lt u.isLt)
  exact (he.trans (Nat.add_le_add_right ht.le _)).trans_eq (by ring)

end BOne.Round
