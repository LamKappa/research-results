import Word3.BatchOutput
import Word3.ArrayChoice

/-! Load one group into a reusable window. Registers 0 through 8 are
also available for the translated call; no input table is supplied. -/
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

def Outside (C : Context X) (lo high : X → ℕ) (x : X) (s y : Store) :=
  ∀ i ≥ 9, i < C.first ∨ C.fence x ≤ i → i < lo x ∨ high x ≤ i → y i = s i

structure Bay (C : Context X) (Q : X → Task T w)
    (U : Panel.Engine T) (B : X → ℕ)  : Prop extends Interface C Q where
  first : 9 ≤ C.first
  base : NatFast C B
  fits : ∀ {x D s}, C.ready x D s →
    9 ≤ C.fence x ∧ C.fence x ≤ B x ∧ B x+(Q x).space U ≤ D.words
  intact : ∀ {x D s y}, C.ready x D s →
    (∀ i ≥ 9, i < B x ∨ B x+(Q x).space U ≤ i → y i = s i) → C.ready x D y

namespace Bay
variable (b : Bay C Q U B)
include b

omit b in
theorem cap_start (Q : X → Task T w) (x : X) (U : Panel.Engine T) : 97 ≤ (Q x).cap U := by
  unfold Task.cap Panel.Engine.capacity volume Word3.Stream.pipelineSpace
  omega

theorem space {x D s} (h : C.ready x D s) :
    9 ≤ B x ∧ C.fence x ≤ B x ∧ B x+(Q x).cap U+2*(Q x).count ≤ D.words := by
  have a := b.fits h
  exact ⟨a.1.trans a.2.1,a.2.1,by rw [Nat.add_assoc];exact a.2.2⟩

theorem loc : NatFast C (fun x => B x+(Q x).cap U) :=
  b.base.add (b.toInterface.capacity U)

theorem free :
    Fill.Free C (fun x => B x+(Q x).cap U) (fun x => 2*(Q x).count) := by
  constructor
  · intro x D s h
    obtain ⟨_,lo,hi⟩ := b.space h
    exact ⟨lo.trans (Nat.le_add_right ..),hi⟩
  · intro x D s y h e
    apply b.intact h
    intro i _ hs
    apply e
    unfold Task.space at hs
    omega

theorem record (g : Group C Q u) :
    Does C (fun x => 2*(Q x).count)
      (fun x D m y => C.ready x D y ∧
        Outside C B (fun z => B z+(Q z).space U) x m y ∧
        Trie.Batch.Installed (Relocate.view (B x) y) ((Q x).cap U)
          (Q x).count ((Q x).keys U (u x)) ((Q x).records (u x)).weight) := by
  have p := Pairs.write (K:=fun x => (Q x).keys U (u x))
    (V:=fun x => ((Q x).records (u x)).weight)
    b.free b.loc b.toInterface.count (local_items b.toInterface g U)
  apply p.imp
  rintro x D m y _ ⟨h,r,a⟩
  refine ⟨h,?_,?_⟩
  · intro i _ e hs
    apply r i e
    dsimp only [Task.space] at hs
    change i < B x+(Q x).cap U ∨ B x+(Q x).cap U+2*(Q x).count ≤ i
    omega
  · intro i hi
    rw [Relocate.view,Relocate.view,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]
    exact a i hi

end Bay
end Word3.DenseJob
