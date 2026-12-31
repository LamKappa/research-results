import BOne.ColBatch

/- Adapted from Word3/ColumnArchive.lean, W1. B1 parameter and address specialization. -/

/-!
Actual tour, header generation and readback as a single compiler action.
The producer premise is an execution of the caller's concrete corrected
kernel, in the tour context, with its own payment. There is no table oracle.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
namespace BOne.Bins
open Word3
open Word3.Columns hiding pick fast_left fast_right capacity columnFor retainedCells required_columnFor high size columns live live_valid Decoded decoded_of_output Large dim z digit_small p_high high_small size_power size_charge clocks areas minWord words register readProgram cost Loaded read_run need tariff
open Word3.Ram

variable {X : Type} {C : Context X} {κ p m a g : ℕ} [Fact p.Prime] {kit : BOne.Setup.Rig κ p m a}

theorem compress {L U N : X → ℕ} {P : Goal X} (hn : Tiny C.n N)
    (h : Does C (fun x => N x * (L x+1) + (6+U x)) P) :
    Does C (fun x => L x+U x) P := by
  obtain ⟨c,s,w,k,run⟩ := h
  obtain ⟨j,hj⟩ := hn.add (Tiny.const C.n 7)
  refine ⟨c,s,w,j+k,?_⟩
  intro x D m r
  apply (run r).le
  have he : N x*(L x+1)+(6+U x)+1 ≤ (L x+U x+1)*(N x+7) := by
    rw [Nat.mul_add (L x+U x+1),Nat.mul_comm (L x+U x+1) (N x)]
    have ht := Nat.mul_le_mul_left (N x) (show L x+1 ≤ L x+U x+1 by omega)
    omega
  unfold charge
  rw [Nat.pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (he.trans (Nat.mul_le_mul_left _ (hj x)))

namespace Batch
variable (A : Batch C kit g)

theorem starts {x : X} {D : Device} {r : Store} (hr : C.ready x D r) :
    A.base x + 66 ≤ A.col x := by
  have hv := (A.ready hr).2.1.col_start
  have ht := base_lt (dim κ (C.n x)) (capacity p)
  unfold Columns.base at ht
  omega

theorem stored_move {x : X} {u r : Store}
    (h : Stored (A.inst x) (capacity p) (A.rep x) (A.value x) (A.col x) r)
    (hf : ∀ i ≥ A.col x, u i = r i) :
    Stored (A.inst x) (capacity p) (A.rep x) (A.value x) (A.col x) u := by
  intro t ht j hj E
  exact (hf _ (by omega)).trans (h t ht j hj E)

def archived : Context X where
  n := C.n
  first := C.first
  fence := C.fence
  ready x D r := C.ready x D r ∧
    Stored (A.inst x) (capacity p) (A.rep x) (A.value x) (A.col x) r
  stable := by
    intro x D r u h k
    have lo := (A.ready h.1).1
    have hi := A.starts h.1
    exact ⟨C.stable h.1 k,A.stored_move h.2 (fun _ _ => k _ (.inr (by omega)))⟩

theorem contains : Embeds A.archived C id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.1⟩

theorem terminal : Does A.archived (fun x => 6+A.width x)
    (Answers A.archived kit A.inst A.q A.base A.out) := by
  have hq : NatFast A.archived (fun x => carryWord (A.q x)) :=
    A.contains.nat (u:=fun x => carryWord (A.q x)) A.carryFast
  apply read (C:=A.archived) (I:=A.inst) (kit:=kit) (q:=A.q) (rep:=A.rep) (B:=A.base) (ptr:=A.ptr) (col:=A.col) (out:=A.out) (A.raw.pull A.contains) A.large A.repOk
    (A.contains.nat A.baseFast) (A.contains.nat A.ptrFast) (A.contains.nat A.colFast)
    (A.contains.nat A.outFast) hq
  · intro x D y h
    obtain ⟨hb,hp,hr⟩ := A.ready h.1
    exact ⟨hb,hp,hr,h.2⟩
  · intro x D r u h k
    have ht := A.starts h.1
    exact ⟨A.free h.1 k,A.stored_move h.2 (fun _ _ => k _ (.inr (by omega)))⟩

def Final : Goal X :=
  fun x _ r y => Decoded kit (A.inst x) (C.n x) (A.q x) (A.out x) y ∧
    ∀ i, i < C.first ∨ (C.fence x ≤ i ∧ A.saved x i) →
      i < A.base x ∨ A.base x + endAt (dim κ (C.n x)) (capacity p) ≤ i →
      i < A.out x ∨ A.out x+2*A.width x ≤ i → y i = r i

theorem run {L : X → ℕ}
    (step : Does A.stage (fun j => L j.1.1) A.producer.Step) :
    Does C (fun x => L x+A.width x) A.Final := by
  have tour := A.producer.run (L:=L) A.numFast step
  apply compress A.numTiny
  refine tour.seq A.terminal (fun _ => rfl) (fun _ => rfl)
    (fun _ h => ⟨h.1,A.finish h⟩) ?_
  intro x D r u y _ ht hz
  refine ⟨hz.1,?_⟩
  intro i hi hj hk
  apply Eq.trans _ (ht.2.1 i hi)
  exact hz.2 _ (by rcases hi with hi|hi;exact .inl hi;exact .inr hi.1) hj hk

end Batch
end BOne.Bins
