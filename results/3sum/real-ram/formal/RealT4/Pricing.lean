import RealT4.Dispatch

noncomputable section
namespace RealT4.Random
open RealT4.Board RealT4.Scale RealT4.Probability RealT4.Circuit

def grid (k : ℕ) (x : Instance) :=
  prepare (height k) (rad k) (rad k) (unitScale x) x
def tasks (k : ℕ) (x : Instance) := jobs (grid k x) (C x)
def budget (k : ℕ) (x : Instance) (s : Tape) :=
  (rateR k+1)*(1+tailLength (height k) (grid k x) (tasks k x) s)

def runOn (k : ℕ) (x : Instance) (s : Tape) : List Report :=
  guarded x (results (height k) (grid k x) (C x) s)

variable {k : ℕ} {x : Instance}
theorem area_eq (k : ℕ) (x : Instance) : area (grid k x) = size k := rad_square k
theorem area_lt (k : ℕ) (x : Instance) : area (grid k x) < 2^height k :=
  (area_eq k x).trans_lt (size_small k)

theorem well_grid (hx : Fits (size k) x) (he : empty x=false) :
    Covers (grid k x) x :=
  covered (rad_pos _) (rad_pos _) (nonempty he)
    (fun r => (hx.values r).1.trans (size_small k).le)
    (fun r => (hx.values r).1.trans_eq (rad_square _).symm)

theorem semantics (hx : Fits (size k) x) (s : Tape) : Reports x (runOn k x s) :=
  guarded_ok (fun he _ => result_spec (well_grid hx he) (area_lt _ _) s)

theorem steps_len (g : Grid) (c : ℝ) (n : ℕ) : (Board.trace g c n).2.length=n := by
  induction n <;> simp_all [Board.trace]
theorem all_length (g : Grid) (cs : Ordered.Block) :
    (jobs g cs).length = cs.length*(2*blocks g) := by
  unfold jobs
  rw [List.length_map]
  induction cs with
  | nil => simp [requests]
  | cons a cs ih =>
    change ((path g a.1).map (fun p => (a,p)) ++ requests g cs).length = _
    rw [List.length_append,List.length_map,ih,path,steps_len,List.length_cons,
       Nat.succ_mul cs.length,add_comm]

theorem tasks_size (hx : Fits (size k) x) :
    (tasks k x).length ≤ 2*rateR k := by
  rw [tasks,all_length,←rate_r]
  change (C x).length*(2*rad k) ≤ _
  exact (Nat.mul_le_mul_right _ hx.2.2.1).trans_eq (by ring)

theorem output_size (hx : Fits (size k) x) (s : Tape) :
    (runOn k x s).length ≤ 3*rateR k := by
  apply le_trans (guarded_length (a:=2*rateR k) (b:=size k) _ hx.2.2.1)
  · have := size_r k;omega
  · rw [results,List.length_map,complete_eq,List.length_map]
    exact tasks_size hx

theorem tail_cap (hx : Fits (size k) x) :
    area (grid k x) * potential (grid k x) (tasks k x) ≤ 2^(8*height k) := by
  have ht := potential_cap (grid k x) (tasks k x)
  rw [area_eq] at *
  apply le_trans (Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_right _ (tasks_size hx))))
  unfold size rateR height
  rw [show (2:ℕ)*2^(9*k) = 2^(9*k+1) by rw [pow_succ,mul_comm], ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem expected_budget (hx : Fits (size k) x) :
    total (tapes (height k) (rounds (height k))) (budget k x) ≤
      (tapes (height k) (rounds (height k))).length * (2*(rateR k+1)) :=
  cleanup_expected (area_lt k x) _ (tail_cap hx) _

theorem floor (k : ℕ) (x : Instance) (s : Tape) : rateR k ≤ budget k x s := by
  unfold budget
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem short (k : ℕ) (x : Instance) (s : Tape) : budget k x s ≤ words (height k) 6 := by
  have ha : tailLength (height k) (grid k x) (tasks k x) s ≤ size k := by
    unfold tailLength cleanup
    split
    · exact (area_eq k x).le
    · exact Nat.zero_le _
  have a := w_sum (rateR_short k) (le_refl (words (height k) 0))
  have b := w_sum (le_refl (words (height k) 0)) (ha.trans (size_short k))
  rw [words_zero] at a b
  exact (w_mul a b).trans (words_mono _ (by decide))

end RealT4.Random
