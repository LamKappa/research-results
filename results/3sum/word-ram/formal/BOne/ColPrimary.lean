import BOne.ColArchive
import Word3.SourceIndex

/- Adapted from Word3/ColumnPrimary.lean, W1. B1 parameter and address specialization. -/

/-!
The first-match dictionary returns a one-based nonzero index for an
input target. Translate this once to the zero-based representative
array expected by the decoder. Empty target lists require no reads.
-/
set_option autoImplicit false
namespace BOne.Bins
open Word3
open Word3.Columns hiding pick fast_left fast_right capacity columnFor retainedCells required_columnFor high size columns live live_valid Decoded decoded_of_output Large dim z digit_small p_high high_small size_power size_charge clocks areas minWord words register readProgram cost Loaded read_run need tariff
open Word3.Ram Grouped

def primary {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :=
  (representative v (v i)).getD i

theorem primary_spec {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    representative v (v i) = some (primary v i) ∧ v (primary v i) = v i := by
  obtain ⟨j,hj,hv⟩ := rep_ok (key_mem v i)
  simp only [primary,hj,Option.getD_some,hv,true_and]

theorem primary_le {n : ℕ} (v : Fin n → ℤ) (i j : Fin n) (h : v j = v i) :
    (primary v i).val ≤ j.val := by
  obtain ⟨_,t,ht,he,hs⟩ := List.find?_eq_some_iff_getElem.mp (primary_spec v i).1
  have hv : t = (primary v i).val := by
    rw [←he,List.getElem_finRange]
    rfl
  by_contra! hn
  have h' := hs j.val (by omega)
  rw [List.getElem_finRange] at h'
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne] at h'
  exact h' h

theorem primary_position {n : ℕ} (v : Fin n → ℤ) (i : Fin n) :
    Source.position v (v i) - 1 = ((primary v i).val : ℤ) := by
  rw [Source.position,(primary_spec v i).1]
  simp

theorem primary_ok (x : Instance) : Reps x (primary x.C) :=
  ⟨fun i => (primary_spec x.C i).2, primary_le x.C⟩

variable {X : Type} {C : Context X} {I : X → Instance} {N B ptr : X → ℕ}
    {v : (x : X) → Fin (N x) → ℤ} {κ g : ℕ}

theorem primary_local (h : Source.First C κ v B) :
    Fill.Local C N (fun x i => ((primary (v x) i).val:ℤ)) := by
  intro Y E π e j hj
  exact ((Source.first_slot h e (i:=j) hj).sub (Fast.const E 1)).change
    (fun y => primary_position _ _)

theorem primary_fill (r : Raw C I κ g) (h : Source.First C κ (fun x => (I x).C) B)
    (hp : NatFast C ptr) (free : Fill.Free C ptr (fun x => (I x).c)) :
    Does C (fun x => (I x).c) (fun x D m y => C.ready x D y ∧
      Fill.Frame C ptr (fun x => (I x).c) x m y ∧ RepArray y (ptr x) (primary (I x).C)) :=
  Fill.start free hp r.target (primary_local h)

end BOne.Bins
