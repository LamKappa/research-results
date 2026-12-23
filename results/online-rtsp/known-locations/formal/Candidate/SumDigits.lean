import Candidate.CeilingPair
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
def jointFees (n u v z : Nat) :=
  payable n u && payable n v && payable n z && (u+v == z+repeatDigit padding n)

theorem priced_joint (ok : jointFees n u v z=true) (m : i<n) :
    priceAt (read u i)+priceAt (read v i) ≤ priceAt (read z i) := by
  simp only [jointFees,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,e⟩ := ok
  have diff : checked (List.range n).length
      (grid (List.range n) (fun j => read u j+read v j))
      (grid (List.range n) (fun j => read z j+padding))=true := by
    rw [grid_add,grid_add,read_complete a,read_complete b,read_complete c,←repeated,
      List.length_range,e]
    simp [checked]
  have h := checked_le
    (fun j k => Nat.lt_of_le_of_lt
      (Nat.add_le_add (read_size a (List.mem_range.mp k)) (read_size b (List.mem_range.mp k)))
      (by decide +kernel : 2*padding+2*padding<flag))
    (fun j k => Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (read_size c (List.mem_range.mp k)) padding)
      (by decide +kernel : 2*padding+padding<radix)) diff i (List.mem_range.mpr m)
  have x := Rat.natCast_le_natCast.mpr h
  rw [Rat.natCast_add,Rat.natCast_add] at x
  unfold priceAt;grind

theorem add_price {a c : Record16} {p q : Fee} (r : c=(p.plus q).line)
    (s : scalarUpper (up16 p.line a)≤priceAt (read u i))
    (t : scalarUpper (up16 q.line a)≤priceAt (read v i))
    (ok : jointFees n u v z=true) (m : i<n) :
    scalarUpper (up16 c a)≤priceAt (read z i) := by
  rw [r]
  exact Rat.le_trans (sum_ceil (upper_pair p q a))
    (Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.mpr s)
      (Rat.add_le_add_left.mpr t)) (priced_joint ok m))

end OnlineRTSP.Deterministic.Columns

