import RealT4.APProgram

namespace RealT4.AP
open RealT4.Machine

/-- q is the original number of requests, including all copies. -/
def mainBound (u x y q K : ℕ) := 300000*work x y q K*(u+1)^2
def footprint (u x y q K : ℕ) := 11+4*q+6*y+8*x+mainBound u x y q K
def wordBits (u : ℕ) := 10*u+30

theorem full_bound (u x y q K : ℕ) (hk : 0 < K) : totalCost u x y q K ≤ mainBound u x y q K := by
  obtain ⟨hx,hw⟩ := work_parts x y q K hk
  have h₀ : 1 ≤ work x y q K := by omega
  have h₁ : q ≤ work x y q K := by omega
  have h₂ : K*q ≤ work x y q K :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (slack_pos _) (n:=5))).trans hw
  have h₃ := Nat.mul_le_mul_right u h₀
  have h₄ := Nat.mul_le_mul_right (u*u) h₀
  have h₅ := Nat.mul_le_mul_right u h₁
  have h₆ := Nat.mul_le_mul_right u h₂
  unfold totalCost mainBound startCost inventoryCost manyCost singleCost buildCost
    gatherCost pickCost rowCost depth
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,Nat.zero_le (work x y q K),
    Nat.zero_le (work x y q K*u),Nat.zero_le (work x y q K*u*u)]

variable {u K : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}

theorem lim_mono (u : ℕ) {a b : ℕ} (h : a ≤ b) :
    lim u^a ≤ lim u^b := Nat.pow_le_pow_right (lim_pos _) h

theorem raw_work_le {x y q k : ℕ} (hx : x ≤ lim u) (hy : y ≤ lim u)
    (hq : q ≤ lim u) (hk : k ≤ lim u) :
    work x y q k ≤ 36 * lim u^7 := by
  have hs := (slack_mono hq).trans (Sphere.slack_upper (lim_pos u))
  have he : k*q*slack q^5 ≤ lim u*lim u*(2*lim u)^5 :=
    Nat.mul_le_mul (Nat.mul_le_mul hk hq) (Nat.pow_le_pow_left hs _)
  rw [show lim u*lim u*(2*lim u)^5=32*lim u^7 by ring] at he
  have hu : lim u ≤ lim u^7 := by simpa using lim_mono u (show 1 ≤ 7 by decide)
  have ht := lim_pos u
  unfold work;omega

theorem footprint_short {x y q k : ℕ} (hx : x ≤ lim u) (hy : y ≤ lim u)
    (hq : q ≤ lim u) (hk : k ≤ lim u) :
    footprint u x y q k < 2^wordBits u := by
  have hb : u+1 ≤ lim u := Nat.lt_two_pow_self
  have hc : mainBound u x y q k ≤ 300000*(36*lim u^7)*lim u^2 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 300000 (raw_work_le hx hy hq hk))
      (Nat.pow_le_pow_left hb 2)
  rw [show 300000*(36*lim u^7)*lim u^2=10800000*lim u^9 by ring] at hc
  have ht : lim u ≤ lim u^9 := by simpa using lim_mono u (show 1 ≤ 9 by decide)
  have he : 16777216*lim u^9 ≤ 2^wordBits u := by
    rw [show 16777216=2^24 by decide,lim_pow,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold wordBits;omega)
  have := lim_pos u
  unfold footprint;omega

theorem cap_short (u : ℕ) : cap u < 2^wordBits u :=
  (layout u).full.trans_le (Nat.pow_le_pow_right (by decide) (by unfold depth wordBits;omega))

/-- The input, program, output, timing and addresses are all tied to one invocation.
The finite deterministic program does not depend on the instance or the budget. -/
theorem RawOK.certified (s : RawOK u K X Y Q) {δ : ℝ} (hδ : 0 < δ) :
    Runs (cap u) multiply ((u,K,δ),Q,Y,X) (outputs K X Y Q)
      (mainBound u X.length Y.length Q.length K) ∧
    run multiply ((u,K,δ),Q,Y,X) = outputs K X Y Q ∧
    InputOK (cap u) ((u,K,δ),Q,Y,X) ∧ InputOK (cap u) (outputs K X Y Q) ∧
    cap u < 2^wordBits u ∧
    ∃ I H : Heap, Sound (cap u) I ∧ Sound (cap u) H ∧
      Ext I H (mainBound u X.length Y.length Q.length K) ∧
      Has I (pack ((u,K,δ),Q,Y,X)) ∧ Has H (pack (outputs K X Y Q)) ∧
      H.next ≤ footprint u X.length Y.length Q.length K ∧ H.next < 2^wordBits u := by
  have hr := (s.program hδ).relax (full_bound _ _ _ _ _ s.kp)
  obtain ⟨he,ho,I,H,_,e,si,sh,hi,hy,hc⟩ := hr.storage_bound (s.legal δ)
  rw [raw_cells] at hc
  exact ⟨hr,he,s.legal δ,ho,cap_short u,I,H,si,sh,e,hi,hy,hc,
    hc.trans_lt (footprint_short s.xl s.yl s.ql s.ku)⟩

end RealT4.AP
