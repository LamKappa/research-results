import RP.SF167.CoinNumber
/-! A single integer seed. Low bits are consumed first. The nondrawn tail
does not affect the result. -/
namespace R67.Lottery
open Finset
variable {X : Type}

def readWord : Lottery X → ℕ → X
  | .leaf v,_ => v
  | .roll b next,r =>
    let t := 2^b
    let j := r % t
    readWord (next ⟨j,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) (r/t)

theorem selected (p : X → Prop) (x : Lottery X) (h : x.always p) (r : ℕ) :
    p (x.readWord r) := by
  induction x generalizing r with
  | leaf => exact h
  | roll _ _ ih =>
    rw [readWord]
    exact ih _ (h _) _

theorem slice (b : ℕ) (next : Fin (2^b) → Lottery X) (j : Fin (2^b)) (r : ℕ) :
    readWord (roll b next) (j.val + 2^b*r) = readWord (next j) r := by
  have hp : 0 < (2:ℕ)^b := Nat.pow_pos (by decide)
  have h1 : (j.val + 2^b*r) % (2^b) = j.val := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  have h2 : (j.val + 2^b*r) / (2^b) = r := by
    rw [Nat.add_comm,Nat.mul_add_div hp,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  rw [readWord]
  congr 1
  · exact congrArg next (Fin.ext h1)

theorem pairs (m n : ℕ) (c : ℕ → ℚ) :
    (∑ j : Fin (m*n), c j.val) =
    ∑ i : Fin n, ∑ k : Fin m, c (i.val+n*k.val) := by
  have he := Fintype.sum_equiv (finProdFinEquiv (m:=m) (n:=n))
    (fun z : Fin m × Fin n => c (z.2.val+n*z.1.val))
    (fun z : Fin (m*n) => c z.val) (fun z => by rw [finProdFinEquiv_apply_val])
  rw [Fintype.sum_prod_type,sum_comm] at he
  exact he.symm

theorem identity (f : X → ℚ) (x : Lottery X) (n : ℕ) (h : x.consumes n) :
    (∑ i : Fin (2^n), f (x.readWord i.val)) = ((2^n : ℕ):ℚ) * x.mean f := by
  induction x generalizing n with
  | leaf z => simp [readWord,mean]
  | roll b next ih =>
    have hp : 0 < ((2^b : ℕ):ℚ) := by exact_mod_cast (Nat.pow_pos (by decide : 0 < (2:ℕ)) (n:=b))
    have hn : (2:ℕ)^n=2^(n-b)*2^b := by rw [← pow_add,Nat.sub_add_cancel h.1]
    rw [hn,pairs _ _ (fun j => f (readWord (roll b next) j)),mean,Nat.cast_mul]
    simp only [slice,fun j => ih j _ (h.2 j),← mul_sum]
    field_simp
end R67.Lottery
