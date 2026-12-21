import Word3.RankModulus

/-! Arithmetic on the degree-a base-p encodings, using polynomial reduction
X^a = -b(X). No division in an extension field is required. -/

namespace Word3.Rank.Packed
open Finset
variable {p a : ℕ} [hp : Fact p.Prime]

def entry (p a b i j : ℕ) :=
  if i+1 < a then (if j = i+1 then 1 else 0) else p - digit p a b j

def shiftDigit (p a b u j : ℕ) :=
  (∑ i ∈ range a, digit p a u i * entry p a b i j) % p

def shiftN (p a b u : ℕ) := packN p a (shiftDigit p a b u)

def mulDigit (p a b u v j : ℕ) :=
  (∑ i ∈ range a, digit p a u i * digit p a ((shiftN p a b)^[i] v) j) % p

def mulN (p a b u v : ℕ) := packN p a (mulDigit p a b u v)

def coeff (p a b u v i : ℕ) := digit p a ((mulN p a b u)^[i] v) 0

theorem entry_eq (b : ℕ) (i j : Fin a) :
    (entry p a b i.val j.val : ZMod p) = shiftColumn (unpack p a b) i j := by
  by_cases h : i.val+1 < a
  · simp [entry,shiftColumn,h,Pi.single_apply,Fin.ext_iff]
  rw [entry,ite_eq_right h,shiftColumn,dite_eq_right h]
  rw [Nat.cast_sub (digit_lt _ _ _).le]
  simp [unpack]

theorem shiftDigit_eq (b u : ℕ) (j : Fin a) :
    shiftDigit p a b u j.val = (shift (unpack p a b) (unpack p a u) j).val := by
  rw [shiftDigit, ← ZMod.val_natCast,Finset.sum_range]
  apply congrArg ZMod.val
  rw [shift,Finset.sum_apply,Nat.cast_sum]
  exact sum_congr rfl fun i _ => by rw [Nat.cast_mul, entry_eq];rfl

theorem shiftN_eq (a b u : ℕ) :
    shiftN p a b u = pack (shift (unpack p a b) (unpack p a u)) :=
  packN_eq (shiftDigit_eq _ _)

theorem iterate_shift (a b v i : ℕ) :
    unpack p a ((shiftN p a b)^[i] v) =
    (shift (unpack p a b))^[i] (unpack p a v) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',shiftN_eq,unpack_pack,ih,
      Function.iterate_succ_apply']

theorem mulDigit_eq (b u v : ℕ) (j : Fin a) :
    mulDigit p a b u v j.val =
      (extMul (unpack p a b) (unpack p a u) (unpack p a v) j).val := by
  rw [mulDigit, ← ZMod.val_natCast,Finset.sum_range]
  apply congrArg ZMod.val
  rw [extMul,Finset.sum_apply,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [Nat.cast_mul, ← iterate_shift]
  rfl

theorem mulN_eq (a b u v : ℕ) :
    mulN p a b u v = pack (extMul (unpack p a b) (unpack p a u) (unpack p a v)) :=
  packN_eq (mulDigit_eq _ _ _)

theorem iterate_mul (a b u v i : ℕ) :
    unpack p a ((mulN p a b u)^[i] v) =
    (extMul (unpack p a b) (unpack p a u))^[i] (unpack p a v) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',mulN_eq,unpack_pack,ih,
      Function.iterate_succ_apply']

theorem coeff_eq (ha : 0 < a) (b u v i : ℕ) :
    coeff p a b u v i = (coefficient ha (unpack p a b) (unpack p a u) (unpack p a v) i).val := by
  rw [coeff,coefficient,← iterate_mul]
  exact (digit_at _ ⟨0,ha⟩).symm

end Word3.Rank.Packed
