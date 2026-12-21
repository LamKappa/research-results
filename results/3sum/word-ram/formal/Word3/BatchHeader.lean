import Word3.BatchWindow

/-! Place all dense control registers before either slab. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
variable {Q : X → Task T w} {u : (x : X) → (Q x).Chunk}
variable {B : X → ℕ} {U : Panel.Engine T} {x : X} {D : Device} {s y z : Store}

def header (Q : X → Task T w) (U : Panel.Engine T) (B : X → ℕ) :=
  [Stamp.reg 0 B,
   Stamp.atNat B (fun x => (Q x).v),
   Stamp.atNat (fun x => B x+1) (fun x => (Q x).e),
   Stamp.atNat (fun x => B x+2) (fun x => (Q x).cap U),
   Stamp.atNat (fun x => B x+3) (fun x => (Q x).count)]

namespace Bay
variable (b : Bay C Q U B)
include b

theorem field {i f : X → ℕ} (hi : NatFast C i) (hf : NatFast C f)
    (place : ∀ x, i x=0 ∨ (B x ≤ i x ∧ i x ≤ B x+3)) :
    Stamp.Legal C (Stamp.atNat i f) := by
  have room (x : X) := cap_start Q x U
  refine ⟨hi,hf,?_,?_,?_⟩
  · intro x D m h
    have := b.space h
    have := room x;have := place x
    change i x < D.words
    omega
  · intro x D m h
    have := (b.space h).2.1
    have := b.first
    have := place x
    change i x < C.first ∨ C.fence x ≤ i x
    omega
  · intro x D m h
    apply b.intact h
    intro j hj ht
    have := room x;have := place x
    apply set_ne
    change j ≠ i x
    unfold Task.space at ht
    omega

theorem legal : Stamp.Ready C (header Q U B) := by
  intro r h
  simp only [header,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact b.field (NatFast.const C 0) b.base (fun _ => .inl rfl)
  · exact b.field b.base b.depth.read (fun _ => .inr ⟨le_rfl,by omega⟩)
  · exact b.field (b.base.add (NatFast.const C 1)) b.src.v.read (fun _ => .inr ⟨by omega,by omega⟩)
  · exact b.field (b.base.add (NatFast.const C 2)) (b.toInterface.capacity U)
      (fun _ => .inr ⟨by omega,by omega⟩)
  · exact b.field (b.base.add (NatFast.const C 3)) b.toInterface.count
      (fun _ => .inr ⟨by omega,le_rfl⟩)

theorem jump (h : ∀ x, 9 ≤ B x) :
    Does C (fun _ => 0) (Stamp.Put C (header Q U B)) := by
  apply Stamp.run b.legal
  intro x
  simp [header,Stamp.reg,Stamp.atNat]
  have := h x
  omega

omit b in
theorem outside {j : ℕ} (h : Stamp.Put C (header Q U B) x D s y)
    (low : 9 ≤ j) (e : j < C.first ∨ C.fence x ≤ j) (away : j < B x ∨ B x+3 < j) :
    y j = s j := by
  apply h.frame j e
  intro r hr
  simp only [header,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp only [Stamp.reg,Stamp.atNat] <;> omega

end Bay
end Word3.DenseJob
