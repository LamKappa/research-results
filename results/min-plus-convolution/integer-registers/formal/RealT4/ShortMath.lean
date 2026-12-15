import RealT4.Indexing
import RealT4.Span

/-! Short-word routines use counted iterations of ordinary arithmetic, not
instructions for square roots, logarithms or exponentiation. -/
namespace RealT4.Machine
variable {M h n : ℕ}

abbrev WordArg := ℕ × ℕ
abbrev LogState := ℕ × ℕ
abbrev LogStep := WordArg × ℕ × LogState

def logGate : Gate LogStep LogState :=
  let z := (state : Gate LogStep LogState)
  .branch (.ltn (.nat .div (.snd L) (.lit 2)) z.fst) z
      (.pair (.nat .add z.fst z.fst) (.nat .add z.snd (.lit 1)))

def logP : Code WordArg ℕ :=
  .seq (.loop L (.pair (.lit 1) (.lit 0)) (.gate logGate)) (.gate R)

def logTrace (n i : ℕ) : LogState := (2^(min i n.log2),min i n.log2)

theorem logP_runs (h₂ : 2 ≤ M) (hh : h ≤ M) (hn : n ≤ M) (hf : n < 2^h) :
    Runs M logP (h,n) n.log2 (12+h*60) := by
  have hu : n.log2 ≤ h := by
    by_cases he : n=0
    · subst n; exact (Nat.log2_le_self 0).trans (Nat.zero_le _)
    · exact ((Nat.log2_lt he).mpr hf).le
  apply Runs.seq (y:=logTrace n h) (a:=9+h*60) (b:=2)
  · apply Runs.loop (logTrace n) (fun _ => 57)
    · rfl
    · exact hh
    · simp [Gate.val,logTrace]
    · simp [Gate.safe]
    · simp [Gate.safe]; omega
    · intro i hi
      have hd : n.div 2 ≤ M := (Nat.div_le_self _ _).trans hn
      have hc : n/2 < (logTrace n i).1 ↔ n.log2 ≤ i := by
        unfold logTrace
        dsimp only
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), ← pow_succ]
        by_cases he : n=0
        · subst n
          have hz := Nat.log2_le_self 0
          exact iff_of_true (by positivity) (by omega)
        · rw [← Nat.log2_lt he]; omega
      refine .gate ?_ ?_ (by decide)
      · change (if decide (n/2 < (logTrace n i).1) then logTrace n i
           else ((logTrace n i).1+(logTrace n i).1,(logTrace n i).2+1)) = _
        simp only [decide_eq_true_eq, hc]
        split
        · rename_i he
          simp [logTrace, Nat.min_eq_right he, Nat.min_eq_right (show n.log2 ≤ i+1 by omega)]
        · rename_i he
          simp [logTrace, Nat.min_eq_left (show i ≤ n.log2 by omega),
            Nat.min_eq_left (show i+1 ≤ n.log2 by omega), pow_succ, Nat.mul_two]
      · simp only [logGate,Gate.safe, Gate.val,Arith.act,true_and,and_true]
        refine ⟨⟨by omega,hd⟩,?_⟩
        change if decide (n/2 < (logTrace n i).1) then True else
          ((logTrace n i).1+(logTrace n i).1 ≤ M ∧ 1 ≤ M ∧ (logTrace n i).2+1 ≤ M)
        split
        · trivial
        · rename_i e
          have hu' := mt decide_eq_true e
          have hb : (logTrace n i).2 ≤ i := Nat.min_le_left _ _
          omega
    · simp [Gate.size]
  · exact .gate (by simp [Gate.val,logTrace,Nat.min_eq_right hu])
      (by simp [Gate.safe]) (by decide)
  · omega

abbrev SqrtStep := WordArg × ℕ × ℕ
def sqrtGate : Gate SqrtStep ℕ :=
  let a : Gate SqrtStep ℕ := .nat .add (.fst R) (.lit 1)
  .branch (.ltn (.nat .div (.snd L) a) a) state a
def sqrtP : Code WordArg ℕ := .loop L (.lit 0) (.gate sqrtGate)

theorem sqrtP_runs (hh : h ≤ M) (hn : n ≤ M) (hf : n.sqrt ≤ h) :
    Runs M sqrtP (h,n) n.sqrt (6+h*45) := by
  let v := fun i => min i n.sqrt
  have hv : v h=n.sqrt := Nat.min_eq_right hf
  rw [← hv]
  apply Runs.loop v (fun _ => 42)
  · rfl
  · exact hh
  · simp [Gate.val,v]
  · simp [Gate.safe]
  · simp [Gate.safe]
  · intro i hi
    have he : n/(i+1)<i+1 ↔ n.sqrt ≤ i := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos i),← not_le,← Nat.le_sqrt]
      omega
    refine .gate ?_ ?_ (by decide)
    · change (if decide (n/(i+1)<i+1) then v i else i+1)=v (i+1)
      simp only [decide_eq_true_eq,he]
      unfold v
      split <;> omega
    · have h1 : 1 ≤ M := by omega
      have h2 : i.add 1 ≤ M := hi.trans_le hh
      have hd : n.div (i.add 1) ≤ M := (Nat.div_le_self _ _).trans hn
      simp only [sqrtGate,Gate.safe,Gate.val,Arith.act,h1,h2,hd,true_and,ite_self]
  · simp [Gate.size]

end RealT4.Machine
