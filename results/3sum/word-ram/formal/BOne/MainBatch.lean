import BOne.MainReps

/- Adapted from Word3/MainBatch.lean in W1 for the B1 integer design. -/

/-! All columns for a carry use the same target map and the same
projection. Keep the selected keys and previous carries live. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3900
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
namespace BOne.Main
open Word3
open Ram Carry Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
variable {j : Turn T w N K}

def saved (j : Turn T w N K) (i : ℕ) := keepKey j i ∨ place 8 j ≤ i

def output (j : Turn T w N K) := origin j.x K

theorem weight_le (j : Turn T w N K) {i : ℕ} (hi : 1 ≤ i) : weight j.x ≤ place i j :=
  monotone j.x hi

theorem between (j : Turn T w N K) : place 4 j + 9 + 6 ≤ place 5 j := by
  have h : place 4 j+unit j.x ≤ place 5 j := next_ptr j.x (by decide : 4<5)
  have := gap j.x
  have := two j.x
  omega

theorem head_size (j : Turn T w N K) : 20 ≤ weight j.x :=
  j.1.scratch.trans (lower j 1)

theorem front_weight (j : Turn T w N K) : Setup.front j.x ≤ weight j.x := lower j 1

theorem activeBack (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Embeds (active T w N K) (start T w N K) id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.good.enter⟩

def batch (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) : Bins.Batch (active T w N K) T w where
  inst := inst
  q j := j.q
  rep := rep
  base := place 4
  ptr := place 5
  col := place 6
  out := place 7
  saved := saved
  raw := (Setup.raw T w).pull ((Setup.back T w).chain (readCore T w N K))
  large j := j.x.large
  repOk _ := Bins.primary_ok _
  baseFast := ((Setup.back T w).chain (readCore T w N K)).nat (ptr_read T w 4)
  ptrFast := ((Setup.back T w).chain (readCore T w N K)).nat (ptr_read T w 5)
  colFast := ((Setup.back T w).chain (readCore T w N K)).nat (ptr_read T w 6)
  outFast := ((Setup.back T w).chain (readCore T w N K)).nat (ptr_read T w 7)
  carryFast := by
    refine NatFast.reg (active T w N K) 18 (by decide : 18<20) (fun h => h.good.enter.carry) ⟨2,?_⟩
    intro j
    have h : Columns.carryWord j.q < 2^BOne.Dims.internal κ j.x.n := (Numbering.patterns _ j.q).isLt
    exact h.le.trans ((carry_bound j.x).trans
      ((Nat.le_self_pow (by decide : arena ≠ 0) _).trans (word j.x)))
  ready := fun {j _ _} h =>
    ⟨lower j 4,column_place j.x j.1.cols h.good.enter.room,h.reps⟩
  free := by
    intro j D r u h e
    apply Active.move h
    · exact fun i _ hi => e i (.inl ((low hi).trans_le
        ((weight_le j (by decide : 1≤4)).trans (Nat.le_add_right ..))))
    · exact fun i hi _ => e i (.inr ((between j).trans hi))

theorem cols_end (j : Turn T w N K) :
    place 6 j + (batch T w N K).count j ≤ place 7 j := by
  have h := (map_end j.x j.1.cols).2.1
  rw [Bins.Batch.count,Bins.Batch.jobs,Bins.num,Columns.schedule_length]
  exact (Nat.add_le_add_left h _).trans (next_ptr j.x (by decide : 6<7))

theorem site_low (j : Turn T w N K) : Setup.front j.x ≤ output j :=
  (front j.x).trans (Nat.le_add_right ..)

theorem site_fit (j : Turn T w N K) : output j + width j.x ≤ place 4 j :=
  location_room j.x j.1.small

theorem buffer (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    (batch T w N K).Scratch output := by
  refine ⟨((Setup.back T w).chain (readCore T w N K)).nat (origin_read T w K),?_,?_,?_⟩
  · intro j D y z h e
    apply Active.move h
    · exact fun i _ hi => e _ (.inl ((low hi).trans_le (weight_le j (by decide : 1≤6))))
    · exact fun i _ hi => e _ (.inl hi)
  · exact fun j => .inl ((site_fit j).trans (monotone j.x (by decide : 4 ≤ 6)))
  · rintro j i (lo|hi)
    · exact .inl ((low lo).trans_le (weight_le j (by decide : 1 ≤ 6)))
    · exact .inr ((cols_end j).trans ((monotone j.x (by decide : 7≤8)).trans hi))

end BOne.Main
