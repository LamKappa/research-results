import RealT4.Ladder
import RealT4.Expand

noncomputable section
namespace RealT4.Machine

abbrev HornerIn := Size × (ℝ × RealTree)
abbrev HornerLoop := HornerIn × ℕ × ℝ

/-- The loop literally shifts *one* accumulator k times between adjacent levels. -/
def hornerStep : Code HornerLoop ℝ :=
  let cfg : Gate HornerLoop Size := .fst L
  let j := Gate.nat .sub (.nat .sub cfg.snd.snd (.lit 1)) (.fst R)
  let data : Gate HornerLoop (ℝ × RealTree) := .snd L
  .bind (.seq (.gate (.pair (.pair cfg.fst (.pair j data.snd)) data.fst)) Tree.fetchP)
    (.bind (.seq (.gate (.pair (.fst (.snd (.fst (.fst L)))) (.snd (.snd L)))) shift)
      (.gate (.add R (.snd L))))

def hornerP : Code HornerIn ℝ :=
  .loop (.snd (.snd L)) (.fst R) hornerStep

variable {X : Type}

def suffix (k : ℕ) (xs : List X) (f : X → ℕ × ℝ) (j : ℕ) :=
  total xs (fun x => if j ≤ (f x).1 then 2^(k*((f x).1-j))*(f x).2 else 0)

theorem suffix_step (k : ℕ) (xs : List X) (f : X → ℕ × ℝ) (j : ℕ) :
    suffix k xs f j = sh k (suffix k xs f (j+1)) + sumTo f xs j := by
  unfold suffix sumTo
  rw [sh_spec, ← total_mul]
  unfold total
  rw [← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rcases lt_trichotomy (f x).1 j with h|h|h
  · simp [h.ne, not_le.mpr h, show ¬j+1 ≤ (f x).1 by omega]
  · simp [h]
  · simp only [ite_eq_left h.le, ite_eq_left (show j+1 ≤ (f x).1 from h),
      ite_eq_right h.ne',add_zero]
    have he : (f x).1-j = 1+((f x).1-(j+1)) := by omega
    rw [he, Nat.mul_add, Nat.mul_one,pow_add,mul_assoc]

theorem horner_runs {M h k L : ℕ} (xs : List X) (f : X → ℕ × ℝ)
    (h₂ : 2 ≤ M) (hh : h ≤ M) (hk : k ≤ M) (hl : L ≤ M)
    (hw : L ≤ 2^h) (hf : ∀ x ∈ xs, (f x).1 < L) :
    Runs M hornerP ((h,k,L),0,aggEnd f h xs .empty)
      (suffix k xs f 0) (12 + L*(125+h*100+k*10)) := by
  let v (i : ℕ) := suffix k xs f (L-i)
  have hv : v L = suffix k xs f 0 := by simp [v]
  rw [← hv]
  apply Runs.loop v (fun _ => 122+h*100+k*10)
  · rfl
  · exact hl
  · change (0:ℝ) = suffix k xs f (L-0)
    symm
    exact total_zero (fun x hx => by simp [not_le.mpr (hf x hx)])
  · simp [Gate.safe]
  · simp [Gate.safe]
  · intro i hi
    let j := L - 1 - i
    have hj : j < L := by unfold j; omega
    let t := aggEnd f h xs .empty
    apply Runs.bind (y:=Tree.fetch h j t 0) (a:=78+h*100) (b:=40+k*10)
    · apply Runs.seq (y:=((h,j,t),0)) (a:=37) (b:=40+h*100)
      · refine .gate rfl ?_ (by decide)
        simp [Gate.safe, Gate.val, Arith.act]
        omega
      · exact Tree.fetchP_runs t 0 h₂ hh (hj.le.trans hl)
      · omega
    · apply Runs.bind (y:=sh k (v i)) (a:=27+k*10) (b:=10)
      · apply Runs.seq (y:=(k,v i)) (a:=20) (b:=6+k*10)
        · exact .gate rfl (by simp [Gate.safe]) (by decide)
        · exact shift_runs _ hk
        · omega
      · refine .gate ?_ (by simp [Gate.safe]) (by decide)
        change sh k (v i) + Tree.fetch h j (aggEnd f h xs .empty) 0 = v (i+1)
        rw [aggregate_fetch xs (fun x hx => (hf x hx).trans_le hw) (hj.trans_le hw)]
        dsimp only [v]
        rw [show L - (i+1) = j by unfold j; omega,
          show L - i = j+1 by unfold j; omega, ← suffix_step]
      · omega
    · omega
  · simp [Gate.size, Nat.add_right_comm]

end RealT4.Machine
