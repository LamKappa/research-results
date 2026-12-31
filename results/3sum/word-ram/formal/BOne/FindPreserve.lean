import BOne.FindBody

/- Adapted from Word3/ResolvePreserve.lean in W1 for the B1 integer design. -/

/-! Rank arrays stay inside the common protected prefix. The decoded
columns occupy two consecutive high blocks indexed by original targets. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}

private theorem marks_move {j a b : ℕ} {J : Rank.Deploy.Job p j}
    {P : Rank.Plan p J.dim a b} {r y : Store} (h : J.Marked P r)
    (e : ∀ i, J.O ≤ i → i < J.M → y i = r i) : J.Marked P y := by
  have hM := J.matrix_layout
  have hT : J.total = J.x.a + J.x.b + J.x.c := rfl
  constructor
  · intro i
    exact (e _ (by omega) (by omega)).trans (h.left i)
  · intro i
    exact (e _ (by omega) (by omega)).trans (h.right i)
  · intro i
    exact (e _ (by omega) (by omega)).trans (h.target i)

theorem decoded_move {x : Instance} {n out : ℕ} {r y : Store}
    {q : Carry.Pattern (BOne.Dims.internal κ n)} (h : Bins.Decoded T x n q out r)
    (e : ∀ i, out ≤ i → i < out + 2*Bins.size x p m k n → y i = r i) :
    Bins.Decoded T x n q out y := by
  intro j E
  have hi : Columns.cellID j E < Bins.size x p m k n := Columns.cellID_lt _ _
  have a := e (out+Columns.cellID j E) (by omega) (by omega)
  have b := e (out+Bins.size x p m k n+Columns.cellID j E) (by omega) (by omega)
  simp only [Columns.cellValue,a,b]
  exact h j E

namespace View
variable (v : View T w) {r y : Store}

theorem rank_range {i : ℕ} (h : i < v.J.M) :
    Setup.front v.u ≤ Setup.ranks v.u + i ∧ Setup.ranks v.u + i < Setup.tail v.u := by
  have lo := (Setup.bank_low v.u 7).trans (Setup.bank_le v.u)
  have hi : Setup.ranks v.u + v.J.M = Setup.coeff v.u := rfl
  exact ⟨lo.trans (Nat.le_add_right ..),
    (Nat.add_lt_add_left h _).trans_le (hi.le.trans (Setup.coeff_le v.u))⟩

theorem available_move (h : v.available r)
    (s : ∀ i, Setup.front v.u ≤ i → i < Setup.tail v.u → y i = r i)
    (c : ∀ i, v.out ≤ i → i < v.out+2*v.size → y i = r i) :
    v.available y := by
  have e : ∀ i, v.J.O ≤ i → i < v.J.M →
      Relocate.view (Setup.ranks v.u) y i = Relocate.view (Setup.ranks v.u) r i :=
    fun i _ hi => s _ (v.rank_range hi).1 (v.rank_range hi).2
  exact ⟨h.1.move e,marks_move h.2.1 e,decoded_move h.2.2 c⟩

end View
end BOne.Resolve
