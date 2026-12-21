import Word3.RankApply

/-! Explicit short-word and time bounds for the entire field/menu/projection
instruction tree on the digit dimensions. Constants may depend on p,
K and the source bit-length coefficient κ. No score or subsequent product
algorithm is timed by these bounds. -/

namespace Word3.Rank.ApplyRam
open FieldRam BatchRam DotRam Word3.Ram
variable {p d K n b κ : ℕ} [hp : Fact p.Prime]

def degree (p K : ℕ) [Fact p.Prime] :=
  max 3 (max (FieldRam.exponent p K) (Nat.clog 2 (program p K).size)) + 10

def allowance (p d K n : ℕ) [Fact p.Prime] := (n+1) * (scale p K d)^(degree p K)

theorem bounds (p d K n : ℕ) [hp : Fact p.Prime] :
    steps p d K n ≤ allowance p d K n ∧ words p d K n ≤ allowance p d K n ∧
      cap p d K ≤ allowance p d K n ∧ p*p ≤ allowance p d K n ∧
      (program p K).size ≤ allowance p d K n := by
  let B := scale p K d
  let E := max 3 (max (FieldRam.exponent p K) (Nat.clog 2 (program p K).size))
  let T := (n+1)* B^E
  have hB : 2 ≤ B := scale_two K d
  have he : 3 ≤ E := le_max_left _ _
  have hd : d ≤ B := dimension_le K d
  have hg : B^E ≤ T := Nat.le_mul_of_pos_left _ (by omega)
  have hT : 1 ≤ T := (Scalar.power_one hB E).trans hg
  have hcap : cap p d K ≤ T := (Scalar.power_mono hB
    (show FieldRam.exponent p K ≤ E by unfold E;omega)).trans hg
  have hc : (program p K).size ≤ T :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans ((Nat.pow_le_pow_left hB _).trans
      ((Scalar.power_mono hB (by unfold E;omega)).trans hg))
  have hsize : space p d K ≤ T := (cap_bounds p d K).1.trans hcap
  have hpB : p ≤ B := Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (target_gt_one p d K))
  have h2 := Scalar.power_mono hB (show 2 ≤ E by omega)
  have hp2 : p*p ≤ T := by
    rw [← sq]
    exact (Nat.pow_le_pow_left hpB _).trans (h2.trans hg)
  have hH : height p d K ≤ B^2 := Nat.pow_le_pow_left (degree_upper p d K) _
  have hH' := hH.trans (h2.trans hg)
  have hhn : height p d K * n ≤ T := by
    rw [mul_comm]
    exact Nat.mul_le_mul (Nat.le_succ n) (hH.trans h2)
  have hnd : n*d ≤ T := Nat.mul_le_mul (Nat.le_succ _)
    (hd.trans (by simpa using Scalar.power_mono hB (show 1 ≤ E by omega)))
  have hhnd : height p d K * n * d ≤ T := by
    rw [mul_comm (height p d K),mul_assoc]
    exact Nat.mul_le_mul (Nat.le_succ n)
      ((Nat.mul_le_mul hH hd).trans (by rw [← pow_succ];exact Scalar.power_mono hB he))
  have big : T*1024 ≤ allowance p d K n := by
    change (n+1) * B^E * 1024 ≤ (n+1)*B^(E+10)
    rw [pow_add,← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB 10)
  have hfull : T ≤ allowance p d K n := (Nat.le_mul_of_pos_right _ (by decide : 0<1024)).trans big
  refine ⟨?_,?_,hcap.trans hfull,hp2.trans hfull,hc.trans hfull⟩
  · unfold steps
    rw [show height p d K*(n*(139*d+143)+75) =
      139 * (height p d K*n*d)+143*(height p d K*n)+75*height p d K by ring]
    omega
  · unfold words output source
    omega

def coefficient (p K κ : ℕ) := (2*p + p^(2*K+1))*(κ+4)

omit hp in
theorem digits (hb : 2 ≤ b) (hd : b^d ≤ 4*n^κ) :
    d+2 ≤ (κ+4)*(Nat.clog 2 (n+2)+1) := by
  let L := Nat.clog 2 (n+2)
  have hn : n ≤ 2^L := (Nat.le_add_right _ 2).trans (Nat.le_pow_clog (by decide) _)
  have h : 2^d ≤ 2^(2+L*κ) := by
    rw [pow_add,pow_mul]
    exact (Nat.pow_le_pow_left hb _).trans (hd.trans
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hn _)))
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
  change d+2 ≤ (κ+4)*(L+1)
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_comm κ L]
  omega

theorem polylog (K : ℕ) (hb : 2 ≤ b) (hd : b^d ≤ 4*n^κ) :
    allowance p (d+1) K n ≤
      (n+1)*(coefficient p K κ*(Nat.clog 2 (n+2)+1))^(degree p K) := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply le_trans (scale_linear _ _ _)
  rw [coefficient,mul_assoc]
  exact Nat.mul_le_mul_left _ (digits hb hd)

def wordExponent (p K κ : ℕ) [Fact p.Prime] :=
  1+(Nat.clog 2 (coefficient p K κ)+1)*degree p K

theorem short (K : ℕ) (hb : 2 ≤ b) (hd : b^d ≤ 4*n^κ) :
    allowance p (d+1) K n ≤ (n+2)^wordExponent p K κ := by
  apply le_trans (polylog K hb hd)
  have hc : coefficient p K κ ≤ (n+2)^(Nat.clog 2 (coefficient p K κ)) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_left (by omega) _)
  have hn : Nat.clog 2 (n+2)+1 ≤ n+2 := by
    have h : n+2 ≤ 2^(n+1) := Nat.lt_two_pow_self
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h
    omega
  rw [wordExponent, pow_add (n+2) 1,pow_one,pow_mul,pow_succ]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.mul_le_mul hc hn) _)

end Word3.Rank.ApplyRam
