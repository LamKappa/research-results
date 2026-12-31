import BOne.FindCandidate

/- Adapted from Word3/ResolveDeleted.lean in W1 for the B1 integer design. -/

/-! Both complementary sweeps run over the compacted original indices.
    Every lookup and every scanned item is charged, including misses. -/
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

open Accounting Collision

theorem merge_reindex {a b : ℕ} {f : Fin a → Summary} {g : Fin b → Summary}
    (h : List.ofFn f = List.ofFn g) : Summary.merge f = Summary.merge g := by
  have h' := congrArg List.length h
  rw [List.length_ofFn,List.length_ofFn] at h'
  subst b
  rw [List.ofFn_injective h]

theorem merge_mapped {A B : Type} (xs : List A) (F : A → B) (g : B → Summary) :
    Summary.merge (fun i => g ((xs.map F).get i)) =
    Summary.merge (fun i => g (F (xs.get i))) := by
  apply merge_reindex
  have he {A : Type} (ys : List A) (f : A → Summary) :
      List.ofFn (fun i => f (ys.get i)) = ys.map f := by
    have h := congrArg (List.map f) (List.ofFn_get ys)
    rwa [List.map_ofFn] at h
  rw [he,he xs (fun i => g (F i)),List.map_map]
  rfl

namespace View
variable (v : View T w)

def skipA (j : Fin v.inst.c) (i : Fin v.droppedA.length) :=
  let a := v.inst.A (v.droppedA.get i)
  contribution v.inst v.b v.off v.q j v.tags false (a,v.inst.C j-a)

def skipB (j : Fin v.inst.c) (i : Fin v.droppedB.length) :=
  let b := v.inst.B (v.droppedB.get i)
  contribution v.inst v.b v.off v.q j v.tags true (v.inst.C j-b,b)

theorem mergeA (j : Fin v.inst.c) :
    Summary.merge (v.skipA j) = direct v.inst v.b v.off v.q j v.tags false := by
  unfold direct
  rw [candidates,←discarded_map,List.map_map]
  exact (merge_mapped v.droppedA (fun i => (v.inst.A i,v.inst.C j - v.inst.A i))
    (contribution v.inst v.b v.off v.q j v.tags false)).symm

theorem mergeB (j : Fin v.inst.c) :
    Summary.merge (v.skipB j) = direct v.inst v.b v.off v.q j v.tags true := by
  unfold direct
  rw [candidates,←discarded_map,List.map_map]
  exact (merge_mapped v.droppedB (fun i => (v.inst.C j-v.inst.B i,v.inst.B i))
    (contribution v.inst v.b v.off v.q j v.tags true)).symm

end View
namespace Ready
variable (s : Ready C V) {j : (x : X) → Fin (V x).inst.c}
include s

theorem scanA (hj : NatFast C (fun x => (j x).val)) :
    Scan C (fun x => (V x).droppedA.length)
      (fun x => direct (V x).inst (V x).b (V x).off (V x).q (j x) (V x).tags false) := by
  apply Scan.change (f:=fun x => Summary.merge ((V x).skipA (j x))) _ (fun x => (V x).mergeA _)
  apply Scan.merge (t:=fun x => (V x).skipA (j x)) s.listA.len
  intro Y E π e i hi
  let z := fun y => (V (π y)).droppedA.get (i y)
  have ha := s.data.raw.colA e z (s.listA.item e i hi)
  exact (s.data.pull e).candidateA ha (j:=fun y => j (π y)) (e.nat hj) (fun _ => key_mem _ _)

theorem scanB (hj : NatFast C (fun x => (j x).val)) :
    Scan C (fun x => (V x).droppedB.length)
      (fun x => direct (V x).inst (V x).b (V x).off (V x).q (j x) (V x).tags true) := by
  apply Scan.change (f:=fun x => Summary.merge ((V x).skipB (j x))) _ (fun x => (V x).mergeB _)
  apply Scan.merge (t:=fun x => (V x).skipB (j x)) s.listB.len
  intro Y E π e i hi
  let z := fun y => (V (π y)).droppedB.get (i y)
  have hb := s.data.raw.colB e z (s.listB.item e i hi)
  exact (s.data.pull e).candidateB hb (j:=fun y => j (π y)) (e.nat hj) (fun _ => key_mem _ _)

end Ready
end BOne.Resolve
