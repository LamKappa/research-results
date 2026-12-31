import BOne.ColCopy

/- Adapted from Word3/ColumnCommit.lean, W1. B1 parameter and address specialization. -/

/-! Compose a single reusable-buffer corrected kernel with the archive
    tour. Amplification by the number of monomials is paid via a proved
    fixed polynomial in bit width. No rank-sized workspace is accumulated
    across columns. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace BOne.Bins.Batch
open Word3
open Word3.Columns hiding pick fast_left fast_right capacity columnFor retainedCells required_columnFor high size columns live live_valid Decoded decoded_of_output Large dim z digit_small p_high high_small size_power size_charge clocks areas minWord words register readProgram cost Loaded read_run need tariff
open Word3.Ram

variable {X : Type} {C : Context X} {κ p m a g : ℕ} [Fact p.Prime] {kit : BOne.Setup.Rig κ p m a}
    (A : Batch C kit g) (src : X → ℕ)

def count (x : X) := jobs C κ p x * A.width x

theorem stride (j : Ord C κ p) :
    A.col j.1.1 ≤ A.site j ∧ A.site j + A.length j ≤ A.col j.1.1 + A.count j.1.1 := by
  have h := Nat.mul_le_mul_right (A.width j.1.1) (Nat.succ_le_of_lt j.1.2.isLt)
  rw [Nat.succ_mul] at h
  exact ⟨Nat.le_add_right ..,by rw [site,length,Nat.add_assoc]; exact Nat.add_le_add_left h _⟩

theorem fitsData {x : X} {D : Device} {y : Store} (r : C.ready x D y) :
    C.fence x ≤ A.col x ∧ A.col x + A.count x ≤ D.words := by
  have h := (A.ready r).2.1
  refine ⟨A.producer.above r,?_⟩
  rw [count,jobs,num,schedule_length]
  exact h.col_bound

structure Scratch : Prop where
  fast : NatFast C src
  free : ∀ {x D y z}, C.ready x D y →
    Keep y z (A.col x) (A.col x + A.count x) → C.ready x D z
  apart : ∀ x, Stream.Far (src x) (A.col x) (A.width x) (A.count x)
  protect : ∀ x i, A.saved x i → i < A.col x ∨ A.col x + A.count x ≤ i

theorem bufFree (h : A.Scratch src) : Fill.Free (A.buffered src) A.site A.length := by
  constructor
  · intro j D y r
    have e : A.HasSource src j D y := r
    obtain ⟨h₁,h₂⟩ := A.fitsData e.data
    exact ⟨h₁.trans (A.stride j).1,(A.stride j).2.trans h₂⟩
  intro j D y z r k
  have e : A.HasSource src j D y := r
  have he := k.expand (A.stride j).1 (A.stride j).2
  have hlo := (A.fitsData e.data).1
  have hindex := e.counter
  have hroom := e.room
  have hf : z C.first = y C.first := he _ (.inl (by omega))
  refine ⟨h.free e.data he,e.room,hf.trans hindex,e.lo,e.hi,?_⟩
  intro i hi E
  have ht : cellID i E < A.width j.1.1 := cellID_lt _ _
  have ha := h.apart j.1.1
  unfold Stream.Far at ha
  exact (he _ (by omega)).trans (e.value i hi E)

def Produced : Goal (Ord C κ p) :=
  fun j D r y => C.ready j.1.1 D y ∧ A.current j (src j.1.1) y ∧
    Protect A.stage A.producer.savedDuring j r y ∧
    C.fence j.1.1 ≤ src j.1.1 ∧ src j.1.1 + A.length j ≤ D.words

theorem commit {L : X → ℕ} (h : A.Scratch src)
    (generate : Does A.stage (fun j => L j.1.1) (A.Produced src)) :
    Does A.stage (fun j => L j.1.1 + A.width j.1.1) A.producer.Step := by
  have copy := Fill.start (A.bufFree src h) (A.bufSite src) (A.bufWidth src) (A.bufValues src h.fast)
  have gen : Does A.stage (fun j => L j.1.1) (fun j D r y => A.Produced src j D r y ∧ C.first+2 ≤ C.fence j.1.1) :=
    generate.imp_room (fun _ hroom hg => ⟨hg,hroom⟩)
  refine gen.seq copy (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro j D r y hr hg
    obtain ⟨data,value,frame,lo,hi⟩ := hg.1
    exact ⟨data,hg.2,(frame C.first (.inl (show C.first < C.first+2 by omega))).trans hr.2.1,
      lo,hi,value⟩
  intro j D r u y _ hg ht
  obtain ⟨hd,hf,his⟩ := ht
  refine ⟨hd.data,A.current_of_installed his,?_⟩
  intro i hi
  apply Eq.trans _ (hg.1.2.2.1 i hi)
  apply hf i
  · rcases hi with hi|hi
    · exact .inl hi
    exact .inr hi.1
  rcases hi with hi|⟨_,hk|hk⟩
  · have hbase := (A.fitsData hd.data).1
    have hsite := (A.stride j).1
    have hroom := hd.room
    change i < C.first+2 at hi
    exact .inl (by omega)
  · have hp := h.protect _ _ hk
    have ht := A.stride j
    omega
  · have hlo : A.col j.1.1 + (j.1.2.val+1)*A.width j.1.1 ≤ i := hk.1
    rw [Nat.succ_mul,←Nat.add_assoc] at hlo
    exact .inr hlo

theorem run_buffered {L : X → ℕ} (h : A.Scratch src)
    (generate : Does A.stage (fun j => L j.1.1) (A.Produced src)) :
    Does C (fun x => L x + A.width x + A.width x) A.Final :=
  A.run (L:=fun x => L x + A.width x) (A.commit src h generate)

end BOne.Bins.Batch
