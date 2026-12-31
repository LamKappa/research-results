import RP.SF167.GeneralGraph
namespace R67.Grid
def size (m : ℕ) := (2*m+1)*Auction.budget
end R67.Grid
/-! Explicit bounds for the number of effective letters, price moves, and
post-clipping orders. No enumeration of all masks is needed for these bounds. -/
namespace R67.Net
open Finset Grid
noncomputable section
open scoped Classical
variable {V E D I : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
  (g : Net V E D)

theorem batch_length (P : Finset E) (s t : ℚ) :
    (g.batch P s t).length ≤ Fintype.card V := by
  unfold batch
  split
  · let _ := g.data.codeV
    rw [List.length_map,length_serial]
    exact (card_filter_le _ _).trans (card_image_le.trans_eq (card_univ))
  · simp

theorem count_records (n : ℕ) (es : List E) (P : Finset E) (w : E → ℚ) (s : ℚ) :
    (g.records (g.growth es n P w) P s).length ≤ n*Fintype.card V := by
  induction n generalizing P w s with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [growth]
    split
    · exact Nat.zero_le _
    cases g.chooseEdge es P w with
    | none => exact Nat.zero_le _
    | some e =>
      let t := g.timeTo P w e
      have h1 := ih (insert e P) (g.updated P w t) (s+t)
      have h2 := g.batch_length P s t
      simp only [records,List.length_append,Nat.succ_mul]
      exact (Nat.add_le_add h2 h1).trans_eq (Nat.add_comm _ _)

def letterBound (V E : Type) [Fintype V] [Fintype E] := Fintype.card E*Fintype.card V
def orderBound (V E : Type) [Fintype V] [Fintype E] :=
  letterBound V E * size (letterBound V E)
theorem labels_bound [Fintype E] [Fintype D] (P : Finset E) (es : List E) :
    (g.labels P (g.ordinary es P)).card ≤ letterBound V E := by
  unfold labels
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fin]
  exact g.count_records _ _ _ _ _

end
end R67.Net

namespace R67.Auction.Desk
variable {I X : Type} [DecidableEq I]

theorem price_calls (d : Desk I) (g : Server I X) (n : ℕ) :
    (d.run g n).bought.length ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run]
    split
    · rw [act]
      split
      · exact Nat.le.step ih
      exact Nat.succ_le_succ ih
    exact Nat.le.step ih

theorem length_bound (d : Desk I) (t : Server I X) {m : ℕ} (hm : d.size ≤ m) :
    (d.sales t).length ≤ m*Grid.size m := by
  have h := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) 1)
    (Nat.mul_le_mul_left budget hm)
  have he : (2*m+1)*(budget*m)=m*Grid.size m := by unfold Grid.size;ring
  exact (d.price_calls t d.fuel).trans (h.trans_eq he)
end R67.Auction.Desk
