import Word3.RankFrameRun

/-! The running sum is taken over all ordinals, including every failed
order test. Strictly increasing coordinates enumerate each frame once. -/
namespace Word3.Rank.Deploy.Job
open Word3.Ram Collision CellRam BinData Finset
variable {p k a b i : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {P : Plan p J.dim a b}

def termC (J : Job p k) (P : Plan p J.dim a b) (z : Frame J.dim (k+k)) :=
  CellRam.result (J.table P z)

def itemC (J : Job p k) (P : Plan p J.dim a b) (i : ℕ) :=
  atOrdinal (Nat.succ_pos J.d) (J.termC P) i

def accrued (J : Job p k) (P : Plan p J.dim a b) (i : ℕ) :=
  ∑ j ∈ range i, J.itemC P j

theorem itemC_le (v : J.Valid) (ha : a ≤ J.h) (i : ℕ) :
    J.itemC P i ≤ J.cellBudget := by
  unfold itemC atOrdinal
  cases he : asFrame (BinData.digits (Nat.succ_pos J.d) (k+k) i) with
  | none => exact Nat.zero_le _
  | some z => exact table_bound (z := z) (P := P) v ha

theorem accrued_succ (J : Job p k) (P : Plan p J.dim a b) (i : ℕ) :
    J.accrued P (i+1) = J.accrued P i + J.itemC P i := sum_range_succ _ _

theorem accrued_zero (J : Job p k) (P : Plan p J.dim a b) :
    J.accrued P 0 = 0 := by simp [accrued]

theorem accrued_le (v : J.Valid) (ha : a ≤ J.h) (hi : i ≤ J.coordinates) :
    J.accrued P i ≤ J.coordinates * J.cellBudget := by
  have h := sum_le_sum (s := range i) (fun j _ => itemC_le (P := P) v ha j)
  simp only [sum_const,card_range,smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ hi)

theorem sum_records (J : Job p k) (P : Plan p J.dim a b)
    (l : List (Frame J.dim (k+k))) :
    (l.map (J.termC P)).sum =
      CellRam.result (l.flatMap (fun z => J.table P z)) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [termC,CellRam.result,List.flatMap_cons,List.map_append,List.sum_append]

theorem accrued_all (v : J.Valid) (P : Plan p J.dim a b) :
    J.accrued P J.coordinates = J.D.cert P k := by
  unfold accrued itemC coordinates
  rw [sum_ordinals,← frames_sum,sum_records]
  exact result_eq_cert _ _ _ (primaries_keys _) (Collision.nodup _) v.rank

end Word3.Rank.Deploy.Job
