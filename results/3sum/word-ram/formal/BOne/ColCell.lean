import BOne.ColBounds

/- Adapted from Word3/ColumnCell.lean, W1. B1 parameter and address specialization. -/

/-! Decode an address by quotient and remainder. The decoded high
    vector is a specification variable. Only its integer remainder
    enters the indexed RAM access. -/
set_option autoImplicit false
namespace BOne.Bins
open Word3
open Word3.Columns hiding pick fast_left fast_right capacity columnFor retainedCells required_columnFor high size columns live live_valid Decoded decoded_of_output Large dim z digit_small p_high high_small size_power size_charge clocks areas minWord words register readProgram cost Loaded read_run need tariff
open Word3.Ram

variable {p h n : ℕ} [NeZero p]

def rowOf (p h n : ℕ) [NeZero p] (i : Fin (cellCount p h n)) : Fin n :=
  ⟨i.val / p^h,(Nat.div_lt_iff_lt_mul (Nat.pow_pos (NeZero.pos _))).mpr i.isLt⟩

def highOf (p h n : ℕ) [NeZero p] (i : Fin (cellCount p h n)) : Rank.Dig p h :=
  (Numbering.labels p h).symm ⟨i.val % p^h,Nat.mod_lt _ (Nat.pow_pos (NeZero.pos _))⟩

theorem recombine (i : Fin (cellCount p h n)) :
    cellID (rowOf p h n i) (highOf p h n i) = i.val := by
  rw [cellID,highOf,Equiv.apply_symm_apply]
  change i.val / p^h * p^h + i.val % p^h = i.val
  rw [Nat.mul_comm,Nat.div_add_mod]

theorem splitCell (j : Fin n) (E : Rank.Dig p h) :
    rowOf p h n ⟨cellID j E,cellID_lt j E⟩ = j ∧
      highOf p h n ⟨cellID j E,cellID_lt j E⟩ = E :=
  cellID_inj (recombine (p:=p) (h:=h) (n:=n) ⟨cellID j E,cellID_lt j E⟩)

variable {X : Type} {C : Context X} {I : X → Instance} {N B H : X → ℕ}
    {v : (x : X) → Fin (N x) → Fin (N x)} {i : (x : X) → Fin (N x)}

theorem rep_fast (b : NatFast C B) (hn : Bound C.n N) (hi : NatFast C (fun x => (i x).val))
    (hv : ∀ {x D m}, C.ready x D m → B x + N x ≤ D.words ∧ RepArray m (B x) (v x)) :
    NatFast C (fun x => (v x (i x)).val) := by
  apply NatFast.load (b.add hi)
  · intro x D m h
    exact ⟨(Nat.add_lt_add_left (i x).isLt _).trans_le (hv h).1,(hv h).2 _⟩
  exact hn.of_le (fun x => (v x (i x)).isLt.le)

theorem cell_fast {u : (x : X) → Fin (cellCount p (H x) (N x))}
    (b : NatFast C B) (hn : Bound C.n N) (hH : NatFast C (fun x => p^H x))
    (hi : NatFast C (fun x => (u x).val))
    (hv : ∀ {x D m}, C.ready x D m → B x + N x ≤ D.words ∧ RepArray m (B x) (v x)) :
    NatFast C (fun x => cellID (v x (rowOf p (H x) (N x) (u x))) (highOf p (H x) (N x) (u x))) := by
  have hr := rep_fast (i:=fun x => rowOf p (H x) (N x) (u x)) b hn (hi.div hH) hv
  exact ((hr.mul hH).add (hi.mod hH (fun _ => Nat.pow_pos (NeZero.pos _)))).change
    (fun x => by rw [cellID,highOf,Equiv.apply_symm_apply]; rfl)

end BOne.Bins
