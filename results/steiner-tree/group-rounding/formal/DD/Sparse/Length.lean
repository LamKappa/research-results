import DD.Target
import DD.Scale.Powers

namespace DD.Sparse
open KSum Physical Finset
variable (g : Input)
def length := (encode g).length
def arc (n : ℕ) :=
  ((Wire.idCodec n).pair (Wire.idCodec n)).pair (Wire.natCodec.pair Wire.natCodec)

theorem small {A : Type} {l : List A} {x : A} (h : x ∈ l) (p : A → List Bool) :
    (p x).length ≤ (l.flatMap p).length := by
  induction l with
  | nil => contradiction
  | cons u l ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

theorem records :
    g.2.1.length + (g.2.1.flatMap (arc g.1).put).length ≤ length g := by
  simp only [length,encode,data,arc,Wire.Codec.pair,Wire.Codec.list,
    Wire.unary,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

theorem thresholds (i : Edges g) :
    ((g.2.1.get i).2.1:ℝ) ≤ 2^(length g) ∧ ((g.2.1.get i).2.2:ℝ) ≤ 2^(length g) := by
  have e : ((arc g.1).put (g.2.1.get i)).length ≤ length g :=
    (small (List.get_mem ..) _).trans ((Nat.le_add_left ..).trans (records g))
  simp only [arc,Wire.Codec.pair,List.length_append,Wire.nat_length] at e
  have value (x : ℕ) (l : Bits.bitLength x ≤ length g) : (x:ℝ) ≤ 2^length g := by
    exact_mod_cast (Bits.lt_pow_bitLength x).le.trans (Nat.pow_le_pow_right (by decide) l)
  exact ⟨value _ (by omega),value _ (by omega)⟩

theorem nonnegative (i : Edges g) : 0 ≤ price g i := by rw [price];positivity

theorem money (ok : valid g) (i : Edges g) :
    Scale.fee (price g) i ≤ 2^length g ∧
    (0 < price g i → 1/(2:ℝ)^length g ≤ price g i) := by
  let a := (g.2.1.get i).2.1
  let b := (g.2.1.get i).2.2
  have b1 : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b from ok i)
  have b0 : 0 < (b:ℝ) := by linarith
  have m : Scale.fee (price g) i = (a:ℝ)/b := by simp [Scale.fee,price,a,b]
  constructor
  · rw [m]
    exact (div_le_self (by positivity) b1).trans (thresholds g i).1
  · intro t
    have a1 : 1 ≤ a := by
      by_contra! d
      have z : price g i = 0 := by
        change (a:ℚ)/b = 0
        rw [show a = 0 by omega];simp
      exact t.ne' z
    change _ ≤ Scale.fee (price g) i
    rw [m]
    exact div_le_div₀ (by positivity) (by exact_mod_cast a1) b0 (thresholds g i).2

theorem fitted (ok : valid g) :
    Scale.Fits (price g) (List.finRange g.2.1.length) (length g) := by
  refine ⟨nonnegative g,fun i => (money g ok i).2,?_⟩
  let R := (List.finRange g.2.1.length).toFinset
  have n : R.card ≤ length g := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_finRange];linarith only [records g]
  have cap : (R.card:ℝ) ≤ 2^length g :=
    by exact_mod_cast n.trans (Nat.lt_two_pow_self.le)
  have u := sum_le_sum (s:=R) (fun i _ => (money g ok i).1)
  rw [sum_const,nsmul_eq_mul] at u
  rw [two_mul,pow_add]
  exact u.trans (mul_le_mul_of_nonneg_right cap (by positivity))
end DD.Sparse
