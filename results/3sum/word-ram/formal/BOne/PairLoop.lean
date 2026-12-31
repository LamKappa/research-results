import BOne.MaskStep

/-! The whole masked family has two persistent witness words per
target and a second pair for copying. A single child tape suffices. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {n : X → ℕ} {a : X → Single} 
namespace Child
variable (A : Child κ w)

def saved (n : X → ℕ) (a : X → Single) (x : X) := pairSize a x + A.maskSpace n a x
def pairs (n : X → ℕ) (a : X → Single) (x : X) := A.pairsOf (n x) (a x) 0

theorem limited (h : Single.Source C n a κ w) (x : X) :
    four a x ≤ A.size (n x) ∧ pairSize a x ≤ A.time (n x) := by
  have b : four a x ≤ A.size (n x) := A.span ((a x).widen (h.valid x))
  have e : pairSize a x ≤ four a x := by unfold pairSize four;omega
  exact ⟨b,e.trans (b.trans (A.bigger _))⟩

theorem safe_mask (h : Single.Source C n a κ w) :
    Iter.Safe C (fun x => qty (n x)) (M:=pairSize a)
      (fun x => A.pairsOf (n x) (a x)) := by
  obtain ⟨t,z⟩ := A.limits h.basic
  exact ⟨t,fun x j _ i => (A.small_pair (a x) (h.valid x) i j).trans (z x)⟩

private theorem boundCost (j M u : ℕ) (h : M ≤ u) :
    M+j*(u+M+M+1)+1 ≤ (u+1)*(j*3+1) := by
  have b := Nat.mul_le_mul_left j (show u+M+M+1 ≤ 3*(u+1) by omega)
  rw [Nat.mul_add (u+1) (j*3),Nat.mul_one,Nat.mul_comm (u+1) (j*3),Nat.mul_assoc j]
  omega

theorem loop (h : Single.Source C n a κ w) :
    Paid C (A.saved n a) (A.time ∘ n) (M:=pairSize a) (A.pairs n a) := by
  let N := fun x => qty (n x)
  let f := fun x => A.pairsOf (n x) (a x)
  have m : NatFast C (pairSize a) := h.length.mul (.const C 2)
  have sm := A.safe_mask h
  have start : Can C (A.saved n a) (pairSize a) (N:=pairSize a) (Iter.first N f) := by
    refine Can.enlarge (S:=pairSize a) (T:=pairSize a) ?_ (fun _ => Nat.le_add_right ..)
      (fun _ => le_rfl)
    refine pointwise m ?_
    intro Y E π e i hi
    exact (Ram.Fast.const E 0).change fun y => (A.init (n:=n (π y)) (a (π y)) (i y)).symm
  have step : Iter.Step C N (A.maskSpace n a) (fun x _ => A.time (n x)+pairSize a x)
      (M:=pairSize a) f := by
    intro Y E π e j hj old
    exact (A.step_run (j:=j) (h.pull e) hj old).code
  have job := Iter.uniform (L:=pairSize a) (S:=A.maskSpace n a)
    (U:=fun x => A.time (n x)+pairSize a x)
    h.jobCount.1 m (fun _ => Nat.le_add_right ..) sm start step
  refine ⟨fun _ => Nat.le_add_right ..,?_,?_⟩
  · obtain ⟨e,g⟩ := sm
    exact ⟨e,fun x => g x 0 (Nat.zero_le _)⟩
  · exact job.tiny ((h.jobCount.2.mul (.const _ 3)).add (.const _ 1))
      (fun x => boundCost _ _ _ (A.limited h x).2)

end Child
end BOne.Single
