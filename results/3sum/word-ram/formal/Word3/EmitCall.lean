import Word3.Emitter

/-! Save and restore the search registers across a translated call.
The prefix appears as the subprogram's input only through ordinary
loads, just as in the correction call. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Emission
open Probe Probe.Axes Ram Probe.Link Probe.Link.Launch
variable {κ p m k W U : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {r y : Store} {s K : ℕ}
open Rank.Deploy
variable {Z : Panel.Engine T} {x : Stage T W U} {mem : Store}

theorem begin_run (h : x.Ready mem) (hs : x.sh.base ≤ D.words)
    (fit : Ram.Fits D.limit mem) :
    ∃ t, Run D.input D.length D.words D.limit Sheet.prologue mem (Sheet.start mem) t ∧ t ≤ 120 ∧
    Host.point x.sh.base s D (Stage.ctx T W U) x (Sheet.start mem) ∧ Sheet.start mem 0=x.sh.base ∧
    Ram.Fits D.limit (Sheet.start mem) ∧ ∀ i, x.task.J.static i →
      Link.moved mem Task.save i=mem i := by
  have := x.task.areas
  have hl : x.task.J.tmp ≤ x.sh.location := x.sh.lo
  have := x.sh.high
  obtain ⟨t,r,c,f⟩ := moves_run (D:=D) Task.save (by
    intro a h
    simp only [Task.save,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega) fit
  have run : Run D.input D.length D.words D.limit (.atom (.copy 0 (Task.H+34)))
      (Link.moved mem Task.save) (Sheet.start mem) 16 :=
    .atom ⟨by omega,by unfold Task.H;omega⟩ (f _)
  have keep (i : ℕ) (hi : x.task.J.static i) : Link.moved mem Task.save i=mem i := by
    unfold Job.static at hi
    apply moved_outside
    intro a h
    simp only [Task.save,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega
  refine ⟨_,r.seq run,?_,⟨?_,mem,h,?_⟩,?_,run.safe f,keep⟩
  · simp only [Task.save,List.length_cons,List.length_nil] at c
    omega
  · change x.sh.base ≤ x.sh.base-9+9;omega
  · intro i hi
    have := Stage.HeldSlot.bounds _ hi
    change Sheet.start mem (9+(i-9))=mem i
    rw [Nat.add_sub_of_le (by omega)]
    rcases hi with hi|hi
    · exact (set_ne _ _ (by omega)).trans (keep _ hi)
    · exact Sheet.start_same _ (by have hq : x.task.J.tmp ≤ i := hi.1;omega)
  · have hv := Sheet.start_same mem (by unfold Task.H;omega : 38 ≤ Task.H+34)
    unfold Sheet.start at hv ⊢
    rw [set_ne _ _ (by unfold Task.H;omega)] at hv
    exact (set_same ..).trans (hv.trans h.base)



theorem more (n l d : ℕ) :
    120+(32*(16+charge n l d+1)+86+1)+1 ≤ charge n l (d+10) := by
  have hz : 1 ≤ charge n l d :=
    (Nat.one_le_pow _ _ (Nat.zero_lt_of_lt (bits_two n))).trans (charge.ge ..)
  have hf : 1024 ≤ Ram.bits n ^ 10 :=
    (by decide : 1024 ≤ 2^10).trans (Nat.pow_le_pow_left (bits_two _) _)
  have mul := Nat.mul_le_mul_left (charge n l d) hf
  have he : charge n l (d+10) = charge n l d * Ram.bits n^10 := by
    unfold charge;rw [pow_add,←mul_assoc]
  rw [he];omega

end Word3.Emission
