import Candidate.Offline2087.Dispatch
namespace Offline2087.Island
open OnlineRTSP OnlineRTSP.Network Quota
variable {C V : Type}

theorem total_part (d : Space V) (g : Graph V) (P : V → Bool) :
    sumOn (part g P) (fare d)=sumOn g (fun e => if P e.1 then fare d e else 0) := by
  induction g with
  | nil => rfl
  | cons e g ih =>
    change sumOn (part _ P) _=(if P e.1 then fare d e else 0)+_
    unfold part at *
    rw [List.filter_cons]
    split
    · exact congrArg (fare d e+·) ih
    · rw [Rat.zero_add];exact ih

theorem complement (d : Space V) (g : Graph V) (P : V → Bool) :
    sumOn (part g P) (fare d)+sumOn (part g (fun v => !(P v))) (fare d)=sumOn g (fare d) := by
  rw [total_part,total_part,←sumOn_add]
  apply sumOn_congr;intro e _
  split <;> grind

variable [DecidableEq C] [DecidableEq V] {c : Axis C} (d : Space V)
    (ports : C → List V) (old : Paint C V) (g : Graph V) (b : V → Bool)
theorem total (h : c.Good) :
    sumOn c.labels (Paint.fee d (lots c ports old g b))=sumOn (part g b) (fare d) := by
  have step (i : C) : Paint.fee d (lots c ports old g b) i=
      sumOn g (fun e => if area c ports old g b i e.1 then fare d e else 0) := total_part _ _ _
  have eq : Paint.fee d (lots c ports old g b) = (fun i => sumOn g (fun e => if area c ports old g b i e.1 then fare d e else 0)) := funext step
  rw [eq]
  rw [commute c.labels g (fun i e => if area c ports old g b i e.1 then fare d e else 0),total_part]
  apply sumOn_congr;intro e _
  rw [← Payment.sum_one h.clean (h.full (last c ports old g e.1))
    (fun _ => if b e.1 then fare d e else 0)]
  apply sumOn_congr;intro i _
  unfold area;grind

theorem bill_le (h : c.Good) (i : C) :
    Paint.bill c d (lots c ports old g b) i ≤ sumOn (part g b) (fare d) := by
  rw [←total d ports old g b h]
  apply sumOn_mono;intro j _
  split
  · exact Rat.le_refl
  · unfold Paint.fee;exact nn_sum (fun _ _ => d.pos ..)

theorem bill_off (i : C)
    (early : ∀ x, b x=true → c.rank (last c ports old g x)<c.rank i) :
    Paint.bill c d (lots c ports old g b) i=0 := by
  apply Eq.trans _ (all_zero c.labels)
  apply sumOn_congr;intro j _
  split
  · next s =>
    have r : lots c ports old g b j=[] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e p
      have u := (List.mem_filter.mp p).2
      simp only [area,Bool.and_eq_true,decide_eq_true_eq] at u
      have t := early e.1 u.1
      rw [u.2] at t;omega
    rw [Paint.fee,r];rfl
  · rfl
end Offline2087.Island
