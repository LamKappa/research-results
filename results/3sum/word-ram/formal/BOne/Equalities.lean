import BOne.PaintJobs
import BOne.DigitCode
import BOne.MapUse

/-! A single sparse signed dictionary for the three intersections
to be subtracted from the unrestricted ordered-pair totals. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}

namespace Corrections
open Finset

def encode (z : ℤ) := 2*z.toNat + 2*(-z).toNat + boolNat (z<0)
def code (j : Fin 5) (z : ℤ) := encode z * 5 + j.val

theorem inj {t j : Fin 5} {y z : ℤ} : code t y = code j z ↔ t=j ∧ y=z := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := Kron.block_inj t.isLt j.isLt h
    refine ⟨Fin.ext b,?_⟩
    unfold encode boolNat at a
    split_ifs at a <;> omega
  · rintro ⟨rfl,rfl⟩;rfl

def dim (κ n : ℕ) := (κ+6)*width n
theorem fits {z : ℤ} {n : ℕ} (h : z.natAbs ≤ 2*n^κ) (j : Fin 5) :
    code j z < 2^dim κ n := by
  have a : n+2 ≤ 2^width n := (Nat.log2_lt (by omega : n+2≠0)).mp
    (show (n+2).log2 < width n from Nat.lt_succ_self _) |>.le
  rw [dim,Nat.mul_comm, pow_mul]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_left a (κ+6))
  rw [pow_add]
  have b := Nat.pow_le_pow_left (Nat.le_add_right n 2) κ
  have l := Nat.mul_le_mul_left ((n+2)^κ) (Nat.pow_le_pow_left (Nat.le_add_left 2 n) 6)
  have e : 0 < (n+2)^κ := Nat.pow_pos (by omega)
  unfold code encode boolNat
  split <;> omega

variable (x : Single)
def key (j : Fin 5) (i : x.Pos) := if j.val < 2 then 2*x.val i else x.val i
def weight (j : Fin 5) (i : x.Pos) :=
  if j.val = 0 then (1:ℤ) else if j.val = 1 then x.f i*x.g i else
    if j.val = 2 then 1 else if j.val = 3 then x.g i else x.f i

def ids (z : Fin (x.len*5)) :=
  let r := finProdFinEquiv.symm z
  code r.2 (key x r.2 r.1)
def weights (z : Fin (x.len*5)) :=
  let r := finProdFinEquiv.symm z
  weight x r.2 r.1

def lookup := Dict.total (ids x) (weights x)

theorem exact_value (j : Fin 5) (z : ℤ) :
    lookup x (code j z) = Grouped.mass (key x j) (weight x j) z := by
  rw [lookup,Dict.total,←Equiv.sum_comp (finProdFinEquiv (m:=x.len) (n:=5)),Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single j]
  · simp only [ids,weights,Equiv.symm_apply_apply,inj,true_and]
  · intro k _ ne
    simp [ids,inj,ne]
  · simp

def fixCount (i : x.Pos) (a : ℤ) :=
  a - lookup x (code 0 (-x.val i)) - lookup x (code 2 (-2*x.val i)) -
    lookup x (code 2 (-2*x.val i)) + if x.val i = 0 then 2 else 0

def fixMass (i : x.Pos) (a : ℤ) :=
  a - lookup x (code 1 (-x.val i)) - x.f i * lookup x (code 3 (-2*x.val i)) -
    lookup x (code 4 (-2*x.val i)) * x.g i + if x.val i = 0 then 2*x.f i*x.g i else 0

theorem count_eq (i : x.Pos) (a : ℤ) :
    fixCount x i a = x.correction i (fun _ => 1) (fun _ => 1) a := by
  simp only [fixCount,exact_value,correction,one_mul,mul_one]
  rfl

theorem mass_eq (i : x.Pos) (a : ℤ) : fixMass x i a = x.correction i x.f x.g a := by
  simp only [fixMass,exact_value,correction]
  rfl

end Corrections
end BOne.Single
