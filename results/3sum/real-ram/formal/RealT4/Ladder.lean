import RealT4.Aggregate

noncomputable section
namespace RealT4.Machine

abbrev RealTree := RealT4.Machine.Tree ℝ
abbrev Size := ℕ × ℕ × ℕ
abbrev LadderIn := Size × ℝ
abbrev LadderState := ℝ × RealTree
abbrev LadderLoop := LadderIn × ℕ × LadderState

/-- h address bits, k doublings per digit, L digits. -/
def ladderStep : Code LadderLoop LadderState :=
  .bind (.seq (.gate (.pair (.fst (.snd (.fst L))) (.fst state))) shift)
    (.bind (.seq (.gate (.pair (.pair (.fst (.fst (.fst L)))
      (.pair (.fst (.snd L)) (.snd (.snd (.snd L))))) (.fst (.snd (.snd L))))) Tree.writeP)
      (.gate (.pair (.snd L) R)))

def ladderP : Code LadderIn RealTree :=
  .seq (.loop (.snd (.snd L)) (.pair R .empty) ladderStep) (.gate R)

def steps (h k : ℕ) (δ : ℝ) : ℕ → RealTree
  | 0 => .empty
  | i+1 => Tree.write h i (δ * 2^(k*i)) (steps h k δ i)

theorem steps_at {h L j : ℕ} (k : ℕ) (δ : ℝ) (hl : L ≤ 2^h) (hj : j < L) :
    Tree.fetch h j (steps h k δ L) 0 = δ * 2^(k*j) := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [steps, Tree.fetch_write (hj.trans_le hl) hl]
    split
    · rename_i e; rw [e]
    · exact ih (by omega) (by omega)

theorem ladder_runs {M h k L : ℕ} (δ : ℝ) (h₂ : 2 ≤ M) (hh : h ≤ M)
    (hk : k ≤ M) (hl : L ≤ M) :
    Runs M ladderP ((h,k,L),δ) (steps h k δ L) (20+L*(125+k*10+h*160)) := by
  let v (i : ℕ) : LadderState := (δ*2^(k*i),steps h k δ i)
  apply Runs.seq (y:=v L) (a:=15+L*(125+k*10+h*160)) (b:=2)
  · apply Runs.loop v (fun _ => 122+k*10+h*160)
    · rfl
    · exact hl
    · simp [Gate.val,v,steps]
    · simp [Gate.safe]
    · simp [Gate.safe]
    · intro i hi
      apply Runs.bind (y:=sh k (v i).1) (a:=20+k*10) (b:=100+h*160)
      · apply Runs.seq (y:=(k,(v i).1)) (a:=13) (b:=6+k*10)
        · exact .gate rfl (by simp [Gate.safe]) (by decide)
        · exact shift_runs _ hk
        · omega
      · apply Runs.bind (y:=steps h k δ (i+1)) (a:=85+h*160) (b:=8)
        · apply Runs.seq (y:=((h,i,(v i).2),(v i).1)) (a:=34) (b:=50+h*160)
          · exact .gate rfl (by simp [Gate.safe]) (by decide)
          · exact Tree.writeP_runs (v i).2 (v i).1 h₂ hh (hi.le.trans hl)
          · omega
        · refine .gate ?_ (by simp [Gate.safe]) (by decide)
          change (sh k (δ * 2^(k*i)),steps h k δ (i+1)) = _
          simp only [v,sh_spec, Nat.mul_succ, pow_add, Prod.mk.injEq,and_true]
          ring
        · omega
      · omega
    · simp [Gate.size, Nat.add_right_comm]
  · exact .gate rfl (by simp [Gate.safe]) (by decide)
  · omega

end RealT4.Machine
