import RealT4.ColourBatch

noncomputable section
namespace RealT4.Random
open RealT4.Scale RealT4.Probability RealT4.Board RealT4.Circuit RealT4.Colour

def dyed (l : List ℝ) (t : Paint) := Colour.split (Board.label l) t
def expense (k : ℕ) (l : List ℝ) (s : Tape) :=
  rateR k + total (paints (height k)) (fun t => budget k (dyed l t) s)

def oneList (k : ℕ) (l : List ℝ) (s : Tape) :=
  Colour.answer l (height k) (fun t => runOn k (dyed l t) s)

variable {k : ℕ} {l : List ℝ} {s : Tape}

theorem paid_each {t : Paint} (ht : t ∈ paints (height k)) :
    budget k (dyed l t) s ≤ expense k l s := by
  unfold expense total
  apply le_trans _ (Nat.le_add_left _ _)
  exact List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map_of_mem ht)

theorem paid_floor (k : ℕ) (l : List ℝ) (s : Tape) : rateR k ≤ expense k l s :=
  Nat.le_add_right _ _

theorem masks (h : ℕ) : (paints h).length+1 ≤ slow h 10 := by
  have h₀ := (Nat.le_succ h).trans (h_slow h)
  have h₁ : 24 ≤ slow h 5 :=
    (show 24 ≤ (2:ℕ)^5 by decide).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  rw [paint_size]
  exact s_sum (s_mul (s_mul h₀ h₀) h₁) (le_of_eq (slow_zero h).symm)

theorem paid_short (k : ℕ) (l : List ℝ) (s : Tape) : expense k l s ≤ words (height k) 19 := by
  have h := total_le (xs:=paints (height k)) (f:=fun t => budget k (dyed l t) s)
    (g:=fun _ => words (height k) 6) (fun _ _ => short _ _ _)
  rw [total_const] at h
  have he := (Nat.le_succ _).trans ((masks (height k)).trans (slow_words _ _))
  exact w_sum (rateR_short k) (h.trans (w_mul he le_rfl))

theorem paid_expectation (h : l.length ≤ size k) :
    total (tapes (height k) (rounds (height k))) (expense k l) ≤
     (tapes (height k) (rounds (height k))).length * (2*(rateR k+1)*slow (height k) 10) := by
  let T := tapes (height k) (rounds (height k))
  let P := paints (height k)
  let r := rateR k
  let f := fun (s : Tape) t => budget k (dyed l t) s
  have hx : total P (fun t => total T (fun s => f s t)) ≤
      total P (fun _ => T.length*(2*(r+1))) := by
    apply total_le
    intro a _
    exact expected_budget (fits_split (fit_label h) a)
  rw [total_const] at hx
  change total T (fun s => r+total P (f s)) ≤ _
  rw [total_sum,total_const,total_exchange]
  apply le_trans (Nat.add_le_add_left hx _)
  have hp : P.length+1 ≤ slow (height k) 10 := masks _
  calc
    _ ≤ T.length*(2*(r+1)*(P.length+1)) := by nlinarith
    _ ≤ T.length*(2*(r+1)*slow (height k) 10) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)

theorem one_correct (h : l.length ≤ size k) (s : Tape) :
    DistinctCorrect l (oneList k l s) :=
  Colour.correct (fun t _ => semantics (fits_split (fit_label h) t) s)
    (h.trans (size_small _).le)

end RealT4.Random
