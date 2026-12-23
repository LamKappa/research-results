module

public import OFT.Concatenate
public import OFT.Flow

/-! At least one unit of the tail's capacity is lost for every old
completion. Back-to-back unit releases restore the same number of
active jobs. -/
@[expose] public section

noncomputable section
namespace OFT.Pair.Layout
open Finset
open scoped Classical
variable {q M : ℕ} (L : Layout q) (P : Agent (Jobs q M))

theorem arrivals (t : ℝ) (hl : L.T ≤ t) (hh : t < L.T+M) :
    ∑ j : Fin M, piece (L.trainTime j) 1 t = t-L.T := by
  have he := (L.train M).train (Fin q × Role) t
  have hd : (L.train M).dur = M := by simp [Stream.dur,train]
  rw [hd] at he
  exact he.trans (by change piece L.T M t = _; rw [piece,max_eq_left (by linarith),
    min_eq_left (by linarith)])

theorem pressure (hs : ∀ i, L.Holds P i) (t : ℝ) (hl : L.T ≤ t) (hh : t < L.T+M) :
    3*(q:ℝ) ≤ (P.run (L.data M)).queue (release (L.data M)) t := by
  let D := L.data M
  let A := P.run D
  have ha : Feasible (release D) (size D) A := P.good _
  let active (j : Jobs q M) := if release D j ≤ t ∧ t < A.C j then (1:ℝ) else 0
  let paid (j : Jobs q M) := A.y j t - A.y j L.T
  have hp (j : Jobs q M) : 0 ≤ paid j := sub_nonneg.mpr (ha.mono j hl)
  have he (j : Fin q × Role) : release D (.inl j) ≤ L.T :=
    (L.job_release j.1 j.2).2.le.trans (L.cut_le _)
  have hold (j : Fin q × Role) : 1 ≤ active (.inl j) + paid (.inl j) := by
    by_cases h : t < A.C (.inl j)
    · unfold active
      rw [ite_eq_left (And.intro ((he j).trans hl) h)]
      exact le_add_of_nonneg_right (hp _)
    · unfold active paid
      rw [ite_eq_right (by simp [h]),zero_add,(ha.hits _ _).mpr (le_of_not_gt h)]
      exact (L.retained P hs j).le
  have hnew (j : Fin M) : piece (L.trainTime j) 1 t ≤ active (.inr j) + paid (.inr j) := by
    have hj : release D (.inr j) = L.trainTime j := rfl
    by_cases hr : release D (.inr j) ≤ t
    · by_cases h : t < A.C (.inr j)
      · unfold active
        rw [ite_eq_left (And.intro hr h)]
        exact piece.le.trans (le_add_of_nonneg_right (hp _))
      · unfold active paid
        rw [ite_eq_right (by simp [h]),zero_add,
          (ha.hits _ _).mpr (le_of_not_gt h),ha.start _ _ (L.train_le j),sub_zero]
        exact piece.le
    · unfold active
      rw [ite_eq_right (by simp [hr]),zero_add,
        piece.start zero_le_one ((le_of_not_ge hr).trans_eq hj)]
      exact hp _
  have h1 := sum_le_sum (s:=univ) fun j _ => hold j
  have h2 := sum_le_sum (s:=univ) fun j _ => hnew j
  rw [L.arrivals t hl hh,sum_add_distrib] at h2
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,role_card,
    Nat.cast_mul,Nat.cast_ofNat,sum_add_distrib] at h1
  have hc : ∑ j, paid j ≤ t-L.T := ha.capacity _ _ hl
  rw [Fintype.sum_sum_type] at hc
  have hq : A.queue (release D) t = ∑ j, active j := A.queue_count _ _
  rw [Fintype.sum_sum_type] at hq
  change 3*(q:ℝ) ≤ A.queue (release D) t
  linarith only [h1,h2,hc,hq]

theorem online_cost (hs : ∀ i, L.Holds P i) :
    3*q*(M:ℝ) ≤ (P.run (L.data M)).flow (release (L.data M)) := by
  have h := flow_floor (P.good _) (show L.T ≤ L.T+M by simp) (L.pressure P hs)
  rw [add_sub_cancel_left,mul_comm] at h
  exact h

end OFT.Pair.Layout
