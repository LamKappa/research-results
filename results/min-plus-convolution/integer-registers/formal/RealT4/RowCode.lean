import RealT4.ShortMath

namespace RealT4.Sphere
open RealT4.Machine

/-- Unread quotient, current place value, low part and energy so far. -/
abbrev Reg := (ℕ × ℕ) × (ℕ × ℕ)
def advance (R : ℕ) (z : Reg) : Reg :=
  let digit := z.1.1 % R
  ((z.1.1 / R, (R+R)*z.1.2), z.2.1 + digit*z.1.2, z.2.2+digit*digit)
def trace (R n : ℕ) : ℕ → Reg
  | 0 => ((n,1),0,0)
  | i+1 => advance R (trace R n i)

theorem trace_id (R n i j : ℕ) :
    (trace R n i).1.1 ≤ n ∧ (trace R n i).1.2 = (2*R)^i ∧
    digits R (i+j) n = (trace R n i).2.1 + digits R j (trace R n i).1.1*(trace R n i).1.2 ∧
    energy R (i+j) n = (trace R n i).2.2 + energy R j (trace R n i).1.1 := by
  induction i generalizing j with
  | zero => simp [trace]
  | succ i ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (j+1)
    rw [show i+(j+1)=i.succ+j by omega,digits] at h₃
    rw [show i+(j+1)=i.succ+j by omega,energy] at h₄
    simp only [trace, advance]
    refine ⟨(Nat.div_le_self _ _).trans h₁, ?_, ?_, ?_⟩
    · rw [h₂,pow_succ];ring
    · rw [h₃];ring
    · rw [h₄];ring

def result (z : Reg) := z.2.2*z.1.2+z.2.1

theorem trace_done (R h n : ℕ) : result (trace R n h) = code R h n := by
  obtain ⟨_,hp,hl,he⟩ := trace_id R n h 0
  simp only [digits,energy,zero_mul,add_zero] at hl he
  unfold result code
  rw [hp,hl,he]

abbrev CodeArg := (ℕ × ℕ) × ℕ
abbrev CStep := CodeArg × ℕ × Reg

def rowStep : Gate CStep Reg :=
  let R : Gate CStep ℕ := .fst (.fst L)
  let z := (state : Gate CStep Reg)
  let d := Gate.nat .mod z.fst.fst R
  .pair (.pair (.nat .div z.fst.fst R) (.nat .mul (.nat .add R R) z.fst.snd))
    (.pair (.nat .add z.snd.fst (.nat .mul d z.fst.snd))
      (.nat .add z.snd.snd (.nat .mul d d)))

def encodeP : Code CodeArg ℕ :=
  .seq (.loop (.snd L) (.pair (.pair R (.lit 1)) (.pair (.lit 0) (.lit 0))) (.gate rowStep))
    (.gate (.nat .add (.nat .mul (.snd R) (.snd L)) (.fst R)))

variable {M R h n : ℕ}

theorem trace_bounds (p : 0 < R) (hcap : span R h ≤ M) (i : ℕ) (hi : i ≤ h) :
    (trace R n i).1.2 ≤ M ∧ (trace R n i).2.1 ≤ M ∧ (trace R n i).2.2 ≤ M := by
  obtain ⟨_,he,hd,hs⟩ := trace_id R n i (h-i)
  rw [Nat.add_sub_of_le hi] at hd hs
  have hm := small_digits p h n
  have ho := small_energy p h n
  have hp := Nat.pow_le_pow_right (show 0 < 2*R by positivity) hi
  unfold span at hcap
  have hb := (Nat.le_mul_of_pos_left ((2*R)^h) (Nat.succ_pos (h*R^2))).trans hcap
  have hz := (Nat.le_mul_of_pos_right (h*R^2+1) (show 0 < (2*R)^h by positivity)).trans hcap
  omega

theorem encode_runs (p : 0 < R) (h₂ : 2 ≤ M) (hh : h ≤ M) (hn : n ≤ M)
    (hcap : span R h ≤ M) :
    Runs M encodeP ((R,h),n) (code R h n) (35+h*130) := by
  apply Runs.seq (y:=trace R n h) (a:=18+h*130) (b:=16)
  · apply Runs.loop (trace R n) (fun _ => 127)
    · rfl
    · exact hh
    · rfl
    · simp [Gate.safe]
    · simp [Gate.safe];omega
    · intro i hi
      have hv := (trace_id R n i 0).1.trans hn
      obtain ⟨ha,hb,hc⟩ := trace_bounds (n:=n) p hcap (i+1) hi
      simp only [trace,advance] at ha hb hc
      have hprev : 0 < (trace R n i).1.2 := by
        rw [(trace_id R n i 0).2.1]; positivity
      have hR := (Nat.le_mul_of_pos_right (R+R) hprev).trans ha
      have hq := (Nat.div_le_self (trace R n i).1.1 R).trans hv
      have hr := (Nat.mod_le (trace R n i).1.1 R).trans hv
      refine .gate rfl ?_ (by decide)
      simp only [rowStep,Gate.safe,Gate.val,Arith.act,true_and]
      change (((trace R n i).1.1/R ≤ M) ∧ (R+R ≤ M ∧ _)) ∧ _
      refine ⟨⟨hq,hR,ha⟩,?_,?_⟩
      · exact ⟨⟨hr,(Nat.le_add_left _ _).trans hb⟩,hb⟩
      · exact ⟨⟨hr,hr,(Nat.le_add_left _ _).trans hc⟩,hc⟩
    · simp [Gate.size]
  · refine .gate (trace_done R h n) ?_ (by decide)
    have hv := (small_code p h n).le.trans hcap
    rw [← trace_done] at hv
    simp only [Gate.safe,Gate.val,Arith.act,true_and]
    exact ⟨(Nat.le_add_right _ _).trans hv,hv⟩
  · omega

end RealT4.Sphere
