import BOne.MainWeights

/- Adapted from Word3/MainHeaders.lean in W1 for the B1 integer design. -/

/-! Refresh exactly three writable fields after preparing the weights.
The fields are outside the addresses read by the frozen rank state. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3200
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 460000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
variable {j : Turn T w N K}
variable {a : Index T w N K}

theorem below_unit (h : (stage T w N K).ready a D s) {i : ℕ} (hi : spareSlot i) :
    i < unit (data a) := by
  obtain ⟨_,reg⟩ := (stage_active h).good.result.reg
  obtain ⟨l,r,u⟩ := params_small _ _ reg
  change i=header1 ∨ i=header2 ∨ i=header3 at hi
  rcases hi with rfl|rfl|rfl
  · exact l.trans (r.trans u)
  · exact r.trans u
  · exact u

theorem slot_low (h : (stage T w N K).ready a D s) {i : ℕ} (hi : spareSlot i) :
    Setup.ranks (data a)+i < leftAt a := by
  unfold leftAt
  rw [←pos]
  exact Nat.add_lt_add_left (below_unit h hi) _

theorem no_clash (h : (stage T w N K).ready a D s) {i b : ℕ}
    (hi : spareSlot i) (p : protectedAt (parent a) b) :
    b ≠ Setup.ranks (data a)+i := by
  intro e
  subst b
  have l := (guard_head (parent a)).trans (Nat.le_add_right _ i)
  rcases p with low|⟨_,(small|sel)|big⟩
  · exact (Nat.not_lt_of_le l) low
  · exact (Nat.not_lt_of_le (Nat.le_add_right ..)) small
  · exact sel.2.2 (by rw [Nat.add_sub_cancel_left];exact hi)
  · exact Nat.not_lt_of_le ((weight_le (parent a) (by decide : 1 ≤ 4)).trans big) (slot_low h hi)

def field (i : ℕ) (v : Index T w N K → ℕ) :=
  Stamp.atNat (fun a => Setup.ranks (data a)+i) v

theorem legal {i : ℕ} {v : Index T w N K → ℕ}
    (hi : spareSlot i) (hv : NatFast (stage T w N K) v) :
    Stamp.Legal (stage T w N K) (field i v) := by
  have b := (input_read T w N K).nat (Setup.ranks_read T w)
  refine ⟨b.add (NatFast.const _ i),hv,?_,?_,?_⟩
  · intro a D s r
    exact (slot_low r hi).trans_le
      ((before_end (data a) 1 (by decide)).trans (stage_active r).good.enter.room)
  · exact fun {a _ _} _ => .inr ((front (data a)).trans (Nat.le_add_right ..))
  · intro a D s r
    exact stage_keep r (fun j hj => set_ne _ _ (no_clash r hi hj))

def fields (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) : List (Stamp (Index T w N K)) :=
  [field header1 (fun _ => 2),field header2 (fun a => unit (data a)),
   field header3 (fun a => launch (data a))]

theorem fields_ready (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Stamp.Ready (stage T w N K) (fields T w N K) := by
  have r := input_read T w N K
  have u := r.nat (unit_read T w)
  have n := r.nat (Setup.raw T w).size
  intro t ht
  simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact legal (i:=header1) (.inl rfl) (NatFast.const _ 2)
  · exact legal (i:=header2) (.inr (.inl rfl)) u
  · exact legal (i:=header3) (.inr (.inr rfl))
      ((u.add ((NatFast.const _ 2).mul n)).add (NatFast.const _ 1))

theorem distinct (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Stamp.Separate (fields T w N K) := by
  intro a
  simp only [fields,List.map_cons,List.map_nil,field,Stamp.atNat,
    List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,header1,header2,header3,
    Nat.add_left_cancel_iff]
  decide

end BOne.Main
