import BOne.FindDictionary
import BOne.FindCode

/- Adapted from Word3/ResolveSieve.lean in W1 for the B1 integer design. -/

/-! Sieve only the earliest occurrence of each distinct collided key.
    These are the two lists used by the two complementary scans. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 450000
namespace BOne.Resolve
open Word3 Word3.Resolve
open Ram Grouped
variable {κ p m k w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X} {V : X → View T w}

variable {n : ℕ} {Y' : Type} [DecidableEq Y']

def dropKey (v : Fin n → ℤ) (t : ℤ → Y') (i : Fin n) :=
  Source.isFirst v i && Labels.collides (keys v) t (v i)

def discarded (v : Fin n → ℤ) (t : ℤ → Y') :=
  (List.finRange n).filter (dropKey v t)

theorem discarded_map (v : Fin n → ℤ) (t : ℤ → Y') :
    (discarded v t).map v = Collision.deleted v t := by
  unfold discarded Collision.deleted Collision.unique Collision.primaries
  rw [List.filter_map,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro i _
  simp only [dropKey,Source.isFirst,Function.comp_apply,Bool.and_comm]

theorem discarded_length (v : Fin n → ℤ) (t : ℤ → Y') :
    (discarded v t).length ≤ n :=
  (List.length_filter_le _ _).trans (by simp)

theorem discarded_loss (v : Fin n → ℤ) (t : ℤ → Y') :
    (discarded v t).length ≤ Labels.losses (keys v) t := by
  rw [←List.length_map (f:=v),discarded_map]
  exact Collision.deleted_length _ _

namespace View
variable (v : View T w)
def removeA := dropKey v.inst.A v.tags.left
def removeB := dropKey v.inst.B v.tags.right
def droppedA := discarded v.inst.A v.tags.left
def droppedB := discarded v.inst.B v.tags.right

end View

theorem bool_read {f : X → Bool} (h : NatFast C (fun x => (f x).toNat)) :
    Tests C (fun x => f x = true) := by
  apply NatFast.change h
  intro x
  cases e : f x <;> simp [e,boolNat]

namespace Reads
variable (r : Reads C V)
include r

theorem removeA : Sieve.Local C (N:=fun x => (V x).inst.a) (fun x => (V x).removeA) := by
  intro Y E π e j hj
  have h := Source.first_filter (Setup.firstA T w) (r.banks.chain e) j hj
  have f := (r.pull e).flagA (i:=j) hj
  have a := bool_read (f:=fun y =>
    Labels.collides (keys (V (π y)).inst.A) (V (π y)).tags.left ((V (π y)).inst.A (j y))) f
  exact (h.and a).change (fun _ => by simp [View.removeA,dropKey,Setup.A,View.inst])

theorem removeB : Sieve.Local C (N:=fun x => (V x).inst.b) (fun x => (V x).removeB) := by
  intro Y E π e j hj
  have h := Source.first_filter (Setup.firstB T w) (r.banks.chain e) j hj
  have f := (r.pull e).flagB (i:=j) hj
  have a := bool_read (f:=fun y =>
    Labels.collides (keys (V (π y)).inst.B) (V (π y)).tags.right ((V (π y)).inst.B (j y))) f
  exact (h.and a).change (fun _ => by simp [View.removeB,dropKey,Setup.B,View.inst])

end Reads
end BOne.Resolve
