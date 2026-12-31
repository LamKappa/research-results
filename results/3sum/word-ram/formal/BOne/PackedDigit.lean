import BOne.BucketList

/-! One fixed-scale signed weight and one colour per digit. Code zero
is reserved for a missing record, even if the true weight is zero. -/
set_option autoImplicit false
set_option maxHeartbeats 360000
namespace BOne.Pockets

def gap (W : ℕ) := 2*W+2
def token (W h : ℕ) (x : ℤ) := h*gap W + (x+W+1).toNat
def base (P W : ℕ) := P*gap W
def color (W d : ℕ) := d / gap W
def weight (W d : ℕ) : ℤ :=
  if d = 0 then 0 else (d % gap W:ℕ) - (W:ℤ) - 1

variable {P W h d : ℕ} {x : ℤ}
theorem gap_pos (W : ℕ) : 0 < gap W := by unfold gap;omega
theorem base_pos (h : 0 < P) (W : ℕ) : 0 < base P W := Nat.mul_pos h (gap_pos W)

theorem token_lt (ha : h < P) (hw : x.natAbs ≤ W) :
    token W h x < base P W := by
  have ht : (x+W+1).toNat < gap W := by unfold gap;omega
  have e := Nat.mul_le_mul_right (gap W) ha
  rw [Nat.succ_mul] at e
  exact (Nat.add_lt_add_left ht _).trans_le e

theorem split (h : ℕ) (hw : x.natAbs ≤ W) :
    color W (token W h x) = h ∧ weight W (token W h x) = x ∧ 0 < token W h x := by
  have ht : (x+W+1).toNat < gap W := by unfold gap;omega
  have h₀ : 0 < token W h x := by unfold token;omega
  refine ⟨?_,?_,h₀⟩
  · rw [color,token,Nat.add_comm,Nat.mul_comm h,Nat.add_mul_div_left _ _ (gap_pos W),
      Nat.div_eq_of_lt ht,zero_add]
  · rw [weight,ite_eq_right h₀.ne',token,Nat.add_comm,Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt ht]
    omega

theorem color_lt (hd : d < base P W) : color W d < P := by
  rw [color,Nat.div_lt_iff_lt_mul (gap_pos W)]
  exact hd

theorem sum_upper {α : Type} (l : List α) (f : α → ℤ) (h : ∀ i, (f i).natAbs ≤ W) :
    (l.map f).sum.natAbs ≤ l.length*W := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm _ W]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h x) ih)

structure Packet (n : ℕ) where
  P : ℕ
  W : ℕ
  ink : Fin n → ℕ
  coeff : Fin n → ℤ
  positive : 0 < P
  shade : ∀ i, ink i < P
  bound : ∀ i, (coeff i).natAbs ≤ W

namespace Packet
variable {n : ℕ} (A : Packet n)

def item (i : Fin n) := token A.W (A.ink i) (A.coeff i)
def word (l : List (Fin n)) : ℤ :=
  if A.P = 1 then (l.map A.coeff).sum else encode (base A.P A.W) A.item l
def factor : ℤ := if A.P = 1 then 1 else base A.P A.W
def payload (i : Fin n) : ℤ := if A.P = 1 then A.coeff i else A.item i

theorem bounded (i : Fin n) : A.item i < base A.P A.W := token_lt (A.shade i) (A.bound i)

theorem word_cons (i : Fin n) (l : List (Fin n)) :
    A.word (i::l) = A.payload i + A.factor*A.word l := by
  by_cases h : A.P = 1
  · simp [word,payload,factor,h]
  simp [word,payload,factor,h,cons]

theorem cap {l : List (Fin n)} (hl : l.length ≤ n) {K : ℕ}
    (hk : A.P ≠ 1 → l.length ≤ K) :
    (A.word l).natAbs ≤ n*A.W+(base A.P A.W)^K := by
  unfold word
  split
  · exact (sum_upper l _ A.bound).trans
      ((Nat.mul_le_mul_right _ hl).trans (Nat.le_add_right ..))
  · rename_i h
    rw [Int.natAbs_natCast]
    exact (fits A.bounded l).le.trans
      ((Nat.pow_le_pow_right (base_pos A.positive _) (hk h)).trans (Nat.le_add_left ..))

end Packet
end BOne.Pockets
