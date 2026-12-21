import Word3.RankRawComplete

/-! Combine bounds for one original-tape visit, including the computation of
the input-dependent digit count, field search, carries, and all projections. -/

namespace Word3.Rank.Raw
open Word3.Ram Word3.Carry DotRam BatchRam FieldRam Scalar ApplyRam
variable {p b κ d n h K N : ℕ} [hp : Fact p.Prime] {x : Instance} {m : Store}

def staticSize (p b κ K : ℕ) [Fact p.Prime] :=
  (fullCode p b κ K).size + slot p K + 1 + 17*κ

def mainDegree (p b κ K : ℕ) [Fact p.Prime] :=
  max (max 1 (Nat.clog 2 (staticSize p b κ K)))
    (max (ApplyRam.degree p K) (address p K).exp)

def runDegree (p b κ K : ℕ) [Fact p.Prime] := mainDegree p b κ K + 12

def budget (p b κ K n d : ℕ) [Fact p.Prime] :=
  (n+1)*(scale p K (d+1))^(runDegree p b κ K)

theorem resources (p b κ K d : ℕ) [hp : Fact p.Prime] (hn : N ≤ 3*n) :
    fullTicks p κ d K N ≤ budget p b κ K n d ∧
    fullSpace p (d+1) K N ≤ budget p b κ K n d ∧
    cap p (d+1) K ≤ budget p b κ K n d ∧
    (scale p K (d+1))^(address p K).exp ≤ budget p b κ K n d ∧
    p*p ≤ budget p b κ K n d ∧ (fullCode p b κ K).size ≤ budget p b κ K n d := by
  let B := scale p K (d+1)
  let e := mainDegree p b κ K
  let T := (n+1)*B^e
  have hs := scale_two (p := p) K (d+1)
  have hb : 2 ≤ B := hs
  have e₁ : 1 ≤ e := (le_max_left _ _).trans (le_max_left _ _)
  have e₀ : Nat.clog 2 (staticSize p b κ K) ≤ e := (le_max_right _ _).trans (le_max_left _ _)
  have e₂ : ApplyRam.degree p K ≤ e := (le_max_left _ _).trans (le_max_right _ _)
  have e₃ : (address p K).exp ≤ e := (le_max_right _ _).trans (le_max_right _ _)
  have hdc : d+1 ≤ B := dimension_le _ _
  have hB : B ≤ B^e := by simpa using power_mono hb e₁
  have hm : B^e ≤ T := Nat.le_mul_of_pos_left _ (by omega)
  have haddr := (power_mono hb e₃).trans hm
  have hstatic : staticSize p b κ K ≤ T :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans
      ((Nat.pow_le_pow_left hb _).trans ((power_mono hb e₀).trans hm))
  have hT : 1 ≤ T := (power_one hb _).trans hm
  have hN : N+1 ≤ 3*(n+1) := by omega
  have htrip : (N+1)*B^e ≤ 3*T := by
    unfold T
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hN
  have hlim : ApplyRam.allowance p (d+1) K N ≤ 3*T :=
    (Nat.mul_le_mul_left _ (power_mono hb e₂)).trans htrip
  obtain ⟨ht,hsp,hcap,hp2,_⟩ := ApplyRam.bounds p (d+1) K N
  have hd : d+1 ≤ T := (hdc.trans hB).trans hm
  have hD : N*(d+1) ≤ 3*T := (Nat.mul_le_mul (Nat.le_succ _) (hdc.trans hB)).trans htrip
  have hN' : N ≤ 3*T := (Nat.le_mul_of_pos_right _ (Nat.succ_pos d)).trans hD
  have hfinal : T*4096 ≤ budget p b κ K n d := by
    change (n+1)*B^e*4096 ≤ (n+1)*B^(e+12)
    rw [pow_add,← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb 12)
  unfold staticSize at hstatic
  refine ⟨?_,?_,by omega,?_,by omega,by omega⟩
  · unfold fullTicks ticks readTicks
    rw [show N*((d+1)*224+126) = N*(d+1)*224 + N*126 by ring]
    change B^(address p K).exp ≤ T at haddr
    change (scale p K (d+1))^(address p K).exp ≤ T at haddr
    omega
  · unfold fullSpace
    omega
  · change (scale p K (d+1))^(address p K).exp ≤ T at haddr
    omega

def statedTime (p b κ K n : ℕ) [Fact p.Prime] :=
  (n+1)*(ApplyRam.coefficient p K κ*(Nat.clog 2 (n+2)+1))^(runDegree p b κ K)

def wordFactor (p b κ K : ℕ) [Fact p.Prime] :=
  max (κ+4) (1+(Nat.clog 2 (ApplyRam.coefficient p K κ)+1)*runDegree p b κ K)

theorem polylog_bound (p K : ℕ) [Fact p.Prime] (hb : 2 ≤ b) (hc : Count b (4*n^κ) d) :
    budget p b κ K n d ≤ statedTime p b κ K n := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  apply le_trans (scale_linear _ _ _)
  rw [ApplyRam.coefficient,mul_assoc]
  apply Nat.mul_le_mul_left
  rcases hc.lo with h|h
  · rw [h]
    have h₁ := Nat.le_mul_of_pos_right (κ+4) (Nat.succ_pos (Nat.clog 2 (n+2)))
    exact (show 0+1+1 ≤ κ+4 by omega).trans h₁
  · exact digits hb h

theorem short_time (p b κ K n : ℕ) [Fact p.Prime] :
    statedTime p b κ K n ≤ (n+2)^wordFactor p b κ K := by
  let a := ApplyRam.coefficient p K κ
  have ha : a ≤ (n+2)^(Nat.clog 2 a) :=
    (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_left (by omega) _)
  have hn : Nat.clog 2 (n+2)+1 ≤ n+2 := by
    have h : n+2 ≤ 2^(n+1) := Nat.lt_two_pow_self
    have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr h
    omega
  apply le_trans _ (power_mono (show 2 ≤ n+2 by omega)
    (show 1+(Nat.clog 2 a+1)*runDegree p b κ K ≤ wordFactor p b κ K from le_max_right _ _))
  rw [pow_add (n+2) 1,pow_one,pow_mul,pow_succ]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (Nat.mul_le_mul ha hn) _)

theorem short_inputs (p K : ℕ) [Fact p.Prime] (hb : 2 ≤ b) (hc : Count b (4*n^κ) d)
    (pat : Pattern d) :
    let W := (n+2)^wordFactor p b κ K
    4*n^κ ≤ W ∧ bits pat ≤ W ∧ inputWords n ≤ W := by
  let W := (n+2)^wordFactor p b κ K
  have he : κ+4 ≤ wordFactor p b κ K := le_max_left _ _
  have hbase : 2 ≤ n+2 := by omega
  have h₁ : 4*n^κ ≤ W := by
    apply le_trans _ (power_mono hbase (show 2+κ ≤ wordFactor p b κ K by omega))
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hbase 2) (Nat.pow_le_pow_left (by omega) _)
  have h₂ : inputWords n ≤ W := by
    apply le_trans _ (power_mono hbase (show 1+3 ≤ wordFactor p b κ K by omega))
    rw [pow_add,pow_one]
    have h := Nat.mul_le_mul_left (n+2) (Nat.pow_le_pow_left hbase 3)
    unfold inputWords
    omega
  refine ⟨h₁,?_,h₂⟩
  have hbit := bits_size pat
  rcases hc.lo with h|h
  · rw [show (2:ℕ)^d = 1 by rw [h,pow_zero]] at hbit
    omega
  · exact hbit.le.trans ((Nat.pow_le_pow_left hb d).trans (h.trans h₁))

end Word3.Rank.Raw
