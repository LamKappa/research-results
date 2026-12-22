import RP.SF167.SmallOffers
import RP.SF167.RowLattice

namespace R67
open Finset
namespace Orders
theorem sheet_input (d : ℕ) (V E : Type) [Fintype V] [Fintype E] : d ∣ sheet V E d :=
  ((Nat.dvd_mul_right d _).trans (Nat.dvd_mul_right _ _)).trans (Nat.dvd_mul_right ..)

theorem sheet_pos (V E : Type) [Fintype V] [Fintype E] {d : ℕ} (h : 0 < d) :
    0 < sheet V E d * layer := by
  unfold sheet poolDen baseDen rateDen layer gridMax
  positivity
end Orders

namespace Matrix
structure Shape {E D : Type} (d : ℕ) (B : ℚ) (p : Problem E D) : Prop where
  minimize : Small d B p.minimize
  rows : Rowwise d B p.rows
end Matrix

namespace Solver
open R67.Matrix
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
    [DecidableEq V] [DecidableEq E] [DecidableEq D] [QCode V] [QCode E] [QCode D]
    (g : Net V E D) {d : ℕ}

theorem subtree_grid (hg : g.possible) (hd : 0 < d) (hw : ∀ i,OnGrid d (g.cost i))
    (n : ℕ) (P : Finset E) :
    Rowwise (Orders.sheet V E d * layer) (8*(refundCap*(1+g.bill univ)))
      (subtree g (Orders.row g (Orders.order E)) (Orders.order E) n P) := by
  have h₀ := Orders.sheet_pos V E hd
  have h1 : 1 ≤ 8*(refundCap*(1+g.bill univ)) := by unfold refundCap; linarith only [g.bill_nn univ]
  induction n generalizing P with
  | zero => exact (small_flow _ h1 _).each_grid h₀ le_rfl
  | succ n ih =>
    rw [subtree]
    have h := Orders.data g hg (Orders.listed E) hw P
    obtain ⟨hp,hb⟩ := Orders.local_range g hd (Orders.order E) P
    have hpos := Nat.mul_pos hp (show 0 < layer by decide)
    have hle := Nat.mul_le_mul_right layer hb
    exact ((small_flow _ h1 _).each_grid h₀ le_rfl).append
      ((((small_limits h).append (small_control h)).each_grid hpos hle).append
        (Rowwise.block fun i => ((small_gate h i).each_grid hpos hle).append ((ih _).rename _)))

theorem numerics (hd : 0 < d) (hw : ∀ i, OnGrid d (g.cost i)) :
    Shape (Orders.sheet V E d * layer) (8*(refundCap*(1+g.bill univ))) (program g) := by
  have h1 : 1 ≤ 1+g.bill univ := le_add_of_nonneg_right (g.bill_nn _)
  have h2 : 1 ≤ 8*(refundCap*(1+g.bill univ)) := by unfold refundCap;linarith
  have hm := (Orders.input_narrow g hw ((Orders.sheet_input _ V E).trans
    (Nat.dvd_mul_right _ layer))).1
  have ht : Small (Orders.sheet V E d*layer) (8*(refundCap*(1+g.bill univ)))
      (total g Id.original) :=
    Small.summands _ _ (zero_le_one.trans h2) (fun i => (hm i).increase (by unfold refundCap;linarith))
  have h₀ := Orders.sheet_pos V E hd
  have hs : Shape (Orders.sheet V E d * layer) (8*(refundCap*(1+g.bill univ))) (initialRows g) :=
    ⟨ht,((small_root h2).append (small_flow _ h2 _)).each_grid h₀ le_rfl⟩
  rw [program]
  split
  · next h =>
    split
    · exact hs
    exact ⟨ht,((small_root h2).each_grid h₀ le_rfl).append (subtree_grid _ h hd hw _ _)⟩
  exact hs
end Solver
end R67
