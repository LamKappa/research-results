import BOne.DenseLayout

/-! Uniform bounds on values of one materialised sheet. Missing or
off-grid inputs contribute weight zero. The bound includes the sum
over a complete positional axis. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option synthInstance.maxSize 12288
set_option maxRecDepth 8800
namespace BOne.Pockets.Packet
variable {n : ℕ} (A : Packet n)
theorem norm (l : List (Fin n)) (hl : l.length ≤ n) (j : ℕ) :
    (A.fetch l j).2.natAbs ≤ (n+1)*A.W := by
  by_cases h : A.P = 1
  · rw [A.fetch_one l h]
    simp only
    split
    · exact (sum_upper _ _ A.bound).trans (Nat.mul_le_mul_right _ (by omega))
    · exact Nat.zero_le _
  rw [A.fetch_many l h]
  cases l[j]? with
  | none => exact Nat.zero_le _
  | some i =>
    exact (A.bound i).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

end BOne.Pockets.Packet

namespace BOne.Window.Page
open Word3 Finset
variable {κ p m k w U : ℕ} [hp : Fact p.Prime] {T : Setup.Rig κ p m k}
variable (r : Page T w U)

theorem weight (s : Side) (j : ℕ) (z : r.Place) :
    (r.row s j z).2.natAbs ≤ (r.n+2)^(U+1) := by
  unfold row
  dsimp only
  split
  · rw [pow_succ']
    have e : s.count r+1 ≤ r.n+2 := by have := s.count_le r;omega
    have t := (s.packet r).norm
      (Pockets.group (s.code r) 0 (r.slot (r.decode z))) (Pockets.shorter _ _ _) j
    exact t.trans (Nat.mul_le_mul_right _ e)
  · exact Nat.zero_le _

theorem position_card : Fintype.card r.E ≤ r.n := by
  change Fintype.card (Fin r.depth → Fin (Seven.siteBits*m) → ZMod p) ≤ _
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,ZMod.card,←pow_mul]
  have e : p^Size.middle m r.x.s ≤ p^(Size.middle m r.x.s + Size.rest m r.x.s) :=
    Nat.pow_le_pow_right hp.out.pos (Nat.le_add_right ..)
  exact e.trans r.x.ready.size.low_small

private theorem eq_guard (q : Prop) (u v : Decidable q) (a b : ℤ) :
    @ite ℤ q u a b = @ite ℤ q v a b := by rw [Subsingleton.elim u v]

theorem raw_bound (i j t : ℕ) (z : r.Place) (y : r.G) :
    ((r.layer i j t).raw z y).natAbs ≤ (r.n+2)^(1+((U+1)+(U+1))) := by
  let A := r.layer i j t
  let f := fun x : r.E => if A.F (z-(y,x)) + A.G (y,x) = A.D z
    then A.A (z-(y,x)) * A.B (y,x) else 0
  have each (x : r.E) : (f x).natAbs ≤ (r.n+2)^(U+1)*(r.n+2)^(U+1) := by
    unfold f
    split
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (r.weight .lhs _ _) (r.weight .rhs _ _)
    exact Nat.zero_le _
  have he := Finset.sum_le_card_nsmul (univ : Finset r.E) (fun x => (f x).natAbs) _
    (fun x _ => each x)
  rw [card_univ,smul_eq_mul,←pow_add] at he
  have eq : (r.layer i j t).raw z y = ∑ x, f x := by
    rw [Cells.raw]
    refine sum_congr rfl fun u _ => ?_
    exact eq_guard _ _ _ _ _
  rw [eq,pow_add _ 1,pow_one]
  exact (Int.natAbs_sum_le _ f).trans (he.trans
    (Nat.mul_le_mul_right _ (r.position_card.trans (Nat.le_add_right r.n 2))))

end BOne.Window.Page
