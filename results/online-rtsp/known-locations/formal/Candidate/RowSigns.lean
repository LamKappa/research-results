import Candidate.Slopes
namespace OnlineRTSP.Deterministic

def priceSafe (a : Row) : Bool :=
  decide (0 ≤ a.slope ∧ a.slope ≤ 1 ∧ 0 ≤ a.discount ∧
    a.discount ≤ a.intercept+a.slope ∧ 3/4 < 1+a.intercept-a.discount)

def priceTables := [ordinary,oldRows,narrow,wideRows,quadraticRows]

theorem priceSafe_iff (a : Row) : priceSafe a = true ↔ a.good :=
  decide_eq_true_iff

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem oldCheck : oldRows.all priceSafe = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem slimCheck : narrow.all priceSafe = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem broadCheck : wideRows.all priceSafe = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
theorem quadCheck : quadraticRows.all priceSafe = true := by decide +kernel

theorem good_row {table : List Row} (m : table ∈ priceTables) {a : Row}
    (e : a ∈ table) : a.good := by
  simp only [priceTables,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact (ordinary_good e).1
  · exact (priceSafe_iff _).mp (List.all_eq_true.mp oldCheck a e)
  · exact (priceSafe_iff _).mp (List.all_eq_true.mp slimCheck a e)
  · exact (priceSafe_iff _).mp (List.all_eq_true.mp broadCheck a e)
  · exact (priceSafe_iff _).mp (List.all_eq_true.mp quadCheck a e)

theorem first_cut {a : Row} (h : a.good) (N b S x S' : Rat)
    (cut : 0 ≤ x) (head : S-x ≤ S') :
    a.cost (N-x) (b-x) S' ≤ a.cost N b S := by
  obtain ⟨_,_,n,lo,_⟩ := h
  have r := Rat.mul_le_mul_of_nonneg_left head n
  have q := Rat.mul_le_mul_of_nonneg_right lo cut
  unfold Row.cost
  grind

theorem charge_cut {a : Row} (h : a.good) (N b S x S' : Rat)
    (cut : 0 ≤ x) (head : S-x ≤ S') :
    a.cost (N-x) b S' ≤ x+a.cost N b S := by
  obtain ⟨_,_,n,_,u⟩ := h
  have r := Rat.mul_le_mul_of_nonneg_left head n
  have q := Rat.mul_nonneg (show 0 ≤ 1+a.intercept-a.discount by grind) cut
  unfold Row.cost
  grind

theorem spend_extra {a : Row} (h : a.good) {d e : Rat} (less : d ≤ e) (N b S : Rat) :
    a.cost N (b+e) S-e ≤ a.cost N (b+d) S-d := by
  have m := Rat.mul_le_mul_of_nonneg_right h.2.1 (show 0 ≤ e-d by grind)
  unfold Row.cost
  grind

end OnlineRTSP.Deterministic
