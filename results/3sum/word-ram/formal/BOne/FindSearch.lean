import BOne.FindInverse

/- Adapted from Word3/ResolveSearch.lean in W1 for the B1 integer design. -/

/-! A linear search over low labels for one already chosen high label.
    At most two first-position queries are needed inside one trial. -/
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

open Witness Accounting

theorem inspect_some {x : Instance} {b off d h l : ℕ} (q : Carry.Pattern d)
    (j : Fin x.c) (T : Tags p h l) (i : Fin (p^h)) (u : Fin (p^l)) :
    inspect x b off q j T (some i) u =
      tryAt x b off q j (findPos x.A T.left (label p h i,label p l u))
        (findPos x.B T.right (T.target (x.C j) - (label p h i,label p l u))) :=
  trial_eq T _ _ _ _

def trialAt (v : View T w) (j : Fin v.inst.c)
    (i : Option (Fin (p^v.h))) (u : Fin (p^v.low)) :=
  inspect v.inst v.b v.off v.q j v.tags i u

theorem trial_value (v : View T w) (j : Fin v.inst.c)
    (i : Fin (p^v.h)) (u : Fin (p^v.low)) :
    trialAt v j (some i) u =
      tryAt v.inst v.b v.off v.q j (findPos v.inst.A v.tags.left (label p v.h i,label p v.low u))
        (findPos v.inst.B v.tags.right
          (v.tags.target (v.inst.C j) - (label p v.h i,label p v.low u))) :=
  inspect_some _ _ _ _ _

theorem ref_award (x : Instance) (o : Option Pair) (k : Bool) :
    ref (award x o) k = pick (fun r => takeRef k (Select.getRef x r)) o := by
  cases o <;> rfl

namespace Ready
variable (s : Ready C V) {j : (x : X) → Fin (V x).inst.c}
    {i : (x : X) → Option (Fin (p^(V x).h))} {u : (x : X) → Fin (p^(V x).low)}
include s

theorem attempt (hj : NatFast C (fun x => (j x).val))
    (hi : Fast C (fun x => pos (i x)))
    (hu : NatFast C (fun x => (u x).val)) :
    Quick C (fun x => award (V x).inst (trialAt (V x) (j x) (i x) (u x))) := by
  apply optional (o:=i) hi
  · intro x h
    rw [h];rfl
  intro Y E π e a ha he
  have r := s.pull e
  have t := r.data.target (i:=fun y => j (π y)) (e.nat hj)
  let key := fun y => (label p (V (π y)).h (a y),label p (V (π y)).low (u (π y)))
  let goal := fun y => (V (π y)).tags.target ((V (π y)).inst.C (j (π y)))
  have z : Fields E p (fun y => (V (π y)).h) (fun y => (V (π y)).low) key :=
    label_pair (i:=a) (u:=fun y => u (π y)) r.data.high r.data.low ha (e.nat hu)
  have h₁ := r.findA (u:=key) z
  have h₂ := r.findB (u:=fun y => goal y - key y) (t.sub z)
  have g := r.data.try_at (j:=fun y => j (π y)) (e.nat hj) h₁ h₂
  apply g.change
  intro y
  rw [he,trial_value]

theorem search_low (hj : NatFast C (fun x => (j x).val))
    (hi : Fast C (fun x => pos (i x))) (k : Bool) :
    Linear C (fun x => p^(V x).low) (fun x =>
      pick (fun r => takeRef k (Select.getRef (V x).inst r))
        (first (trialAt (V x) (j x) (i x)))) := by
  apply search (A:=fun _ => Pair)
    (probe:=fun x => trialAt (V x) (j x) (i x))
    (get:=fun x r => takeRef k (Select.getRef (V x).inst r)) (s.data.low.capacity p)
  · intro Y E π e u hu
    have h := (s.pull e).attempt (j:=fun y => j (π y)) (i:=fun y => i (π y))
      (u:=u) (e.nat hj) (e.value hi) hu
    exact h.test.change fun _ => by rw [award_hit,Option.isSome_map]
  intro Y E π e u hu
  have h := (s.pull e).attempt (j:=fun y => j (π y)) (i:=fun y => i (π y))
    (u:=u) (e.nat hj) (e.value hi) hu
  exact (h.field k).change fun _ => ref_award _ _ _

end Ready
end BOne.Resolve
