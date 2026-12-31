import BOne.ColSlots

/- Adapted from Word3/ColumnArea.lean, W1. B1 parameter and address specialization. -/

/-!
The public call interface uses absolute pointers. Only six header slots
contain relative pointers during the relocated invocation. The word span
between those slots and each of the three arrays need not be contiguous.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
namespace BOne.Bins
open Word3
open Word3.Columns hiding pick fast_left fast_right capacity columnFor retainedCells required_columnFor high size columns live live_valid Decoded decoded_of_output Large dim z digit_small p_high high_small size_power size_charge clocks areas minWord words register readProgram cost Loaded read_run need tariff
open Word3.Ram Word3.Zero.Low

variable {κ p m a n B ptr col out s w d K N U : ℕ}

structure Placement (s B d K N U ptr col out : ℕ) : Prop where
  ptr_start : B + endAt d K ≤ ptr
  col_start : B + endAt d K ≤ col
  out_start : B + endAt d K ≤ out
  ptr_bound : ptr+N ≤ s
  col_bound : col+Packet.requestCount d K*U ≤ s
  out_bound : out+2*U ≤ s
  rep_apart : Stream.Far ptr out N (2*U)
  col_apart : Stream.Far col out (Packet.requestCount d K*U) (2*U)

theorem packed (h : B + layout d K N U ≤ s) :
    Placement s B d K N U (B+endAt d K) (B+afterReps d K N) (B+afterData d K N U) := by
  unfold layout afterData afterReps at *
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,.inl (by omega),.inl (by omega)⟩

theorem Placement.localRoom (h : Placement s B d K N U ptr col out) (hw : s ≤ w) :
    Room (s-B) w d K U (col-B) (out-B) ∧ RepRoom (s-B) d K N (ptr-B) (out-B) U := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h
  unfold Stream.Far at h₆ h₇
  exact ⟨⟨by omega,by omega,by omega,by omega,by unfold Stream.Far;omega,by omega⟩,
    ⟨by omega,by omega,by unfold Stream.Far;omega⟩⟩

theorem Placement.low (h : Placement s B d K N U ptr col out) : B+66 ≤ s := by
  have e := base_lt d K
  have u : B + endAt d K ≤ out := h.out_start
  have v := h.out_bound
  unfold base at e
  omega

def fields (κ p m a n B ptr col out carry : ℕ) :=
  headerData (BOne.Dims.internal κ n) (ptr-B) (high p m a n) (col-B) (out-B) carry

variable [Fact p.Prime] {kit : BOne.Setup.Rig κ p m a} {x : Instance} {r y : Store}
    {q : Carry.Pattern (BOne.Dims.internal κ n)} {rep : Fin x.c → Fin x.c}

structure Supplied (kit : BOne.Setup.Rig κ p m a) (x : Instance) (n : ℕ)
    (q : Carry.Pattern (BOne.Dims.internal κ n)) (rep : Fin x.c → Fin x.c)
    (s B ptr col out : ℕ) (r : Store) : Prop where
  place : Placement s B (dim κ n) (capacity p) x.c (size x p m a n) ptr col out
  reps : RepArray r ptr rep
  data : Stored x (capacity p) rep (columns kit x n q) col r

theorem Supplied.localLoaded (h : Supplied kit x n q rep s B ptr col out r)
    (hh : Fill.Installed r (B+9) (fields κ p m a n B ptr col out (carryWord q))) :
    Loaded kit x n q rep (ptr-B) (col-B) (out-B) (Relocate.view B r) := by
  obtain ⟨hd,hp⟩ := headerInstalled hh
  refine ⟨hd,hp,?_,?_⟩
  · intro j
    have hv := h.place.ptr_start
    rw [Relocate.view,←Nat.add_assoc,show B+(ptr-B)=ptr by omega]
    exact h.reps _
  · intro t ht j hj E
    have hv := h.place.col_start
    rw [Relocate.view,←Nat.add_assoc,←Nat.add_assoc,show B+(col-B)=col by omega]
    exact h.data t ht j hj E

theorem decoded_at (hb : B ≤ out) (h : Decoded kit x n q (out-B) (Relocate.view B y)) :
    Decoded kit x n q out y := by
  intro j E
  have e := h j E
  simp only [cellValue,Relocate.view,←Nat.add_assoc,Nat.add_sub_cancel' hb] at e
  exact e

end BOne.Bins
