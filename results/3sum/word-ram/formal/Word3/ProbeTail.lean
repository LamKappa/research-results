import Word3.ProbeTrial
import Word3.ProbeBudget

/-! Every indexed return, including each failed extension, participates in
the actual tail score. This instance of Rank.Returns requires no separate
candidate oracle. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {α G T H A J I : Type} {m k d v : ℕ}
  [Fintype G] [DecidableEq G]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  [Fintype I] [DecidableEq I]
  (b : Block G T H (A × J) A k) (R : Rows I (ell p d) k)
  (X : Rank.Data α p m) (π : Prefix p m d (Hi I H A) (Band I T J))
  (y : Rank.Dig p m →ₗ[ZMod p] Rank.Dig p v)

abbrev Layered (b : Block G T H (A × J) A k) (R : Rows I (ell p d) k) (α : Type) :=
  Σ _ : Level p d, Event b R α

def residual (e : Event b R α) := diff X (eventLeft b R e) (eventRight b R e) (eventTarget b R e)

def report : Rank.Returns (Layered b R α) p m (ell p d) where
  items := events b R (projected X π y)
  level := Sigma.fst
  w e := residual b R X e.2

theorem report_valid (hp : 4 < p) : (report b R X π y).Valid := by
  constructor
  · intro e he
    have hh := (events_mem b R (projected X π y) e).mp he
    exact original_ne X π _ _ _ (event_nonzero b R _ hp _ hh)
  · intro e he
    have hh := (events_mem b R (projected X π y) e).mp he
    change 0 < e.1.val
    by_contra! h
    have h0 : e.1.val = 0 := Nat.eq_zero_of_le_zero h
    have hempty : byLevel b R (projected X π y) (Nat.le_of_lt_succ e.1.isLt) = ∅ := by
      simp only [byLevel]
      have hc := moves_count (Nat.le_of_lt_succ e.1.isLt)
      have hz : (moves (Nat.le_of_lt_succ e.1.isLt)).card = 0 := by
        have hc1 := hc.trans (show 2^e.1.val = 1 by rw [h0,pow_zero])
        omega
      rw [card_eq_zero.mp hz]
      simp
    rw [hempty] at hh
    exact notMem_empty _ hh

theorem report_step (r : Rank.Row p m) :
    report b R X π (Rank.Plan.prepend y r) = (report b R X π y).trial r := by
  have hu : events b R (projected X π (Rank.Plan.prepend y r)) =
      Rank.retained (events b R (projected X π y)) (fun e => residual b R X e.2) r := by
    ext e
    rw [Rank.retained,mem_filter,events_mem,events_mem,byLevel_mem,byLevel_mem]
    unfold passEvents returned
    rw [exact_trial,and_assoc]
    rfl
  unfold Rank.Returns.trial report
  simp only [hu]

variable [DecidableEq α]
  (rh : Codec (Direct p d × Phys.Inter I G))
  (lh : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) (Rank.Dig p v)))

def lengths (j : Level p d) := W b R (projected X π y) rh lh (Nat.le_of_lt_succ j.isLt)

def scoreByLengths := ∑ j : Level p d, lengths b R X π y rh lh j * 2^(ell p d-j.val)

theorem report_count (j : Level p d) :
    (report b R X π y).count j = lengths b R X π y rh lh j :=
  level_count b R (projected X π y) rh lh j

theorem report_total : (report b R X π y).total = scoreByLengths b R X π y rh lh := by
  rw [Rank.Returns.total_by_level]
  exact sum_congr rfl fun j _ => congrArg (· * 2^(ell p d-j.val))
    (report_count b R X π y rh lh j)

theorem trial_total (r : Rank.Row p m)
    (l' : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) (Rank.Dig p (v+1)))) :
    ((report b R X π y).trial r).total =
      scoreByLengths b R X π (Rank.Plan.prepend y r) rh l' := by
  rw [←report_step,report_total b R X π _ rh l']

theorem trial_mean {M : Type} [Fintype M] {K : ℕ} (hp : 4 < p)
    (rows : M → Rank.Row p m) (hm : Rank.Balanced rows K) (hK : 1 ≤ K)
    (l' : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) (Rank.Dig p (v+1)))) :
    Rank.MeanBound p 1 (scoreByLengths b R X π y rh lh)
      (fun i => scoreByLengths b R X π (Rank.Plan.prepend y (rows i)) rh l') := by
  have hh := Rank.Returns.total_mean hm hK (report_valid b R X π y hp)
  rw [report_total b R X π y rh lh] at hh
  simp_rw [trial_total b R X π y rh _ l'] at hh
  exact hh

theorem bound34 (hp : 4 < p) (Y Ystar cap : ℕ)
    (ht : scoreByLengths b R X π y rh lh * Y ≤ cap) :
    lengths b R X π y rh lh (Rank.chosenLevel (ell p d) Y Ystar) * Ystar ≤ cap := by
  rw [←report_total b R X π y rh lh] at ht
  rw [←report_count]
  exact Rank.Returns.work_after_screen (report_valid b R X π y hp) Y Ystar cap ht

end Word3.Probe
