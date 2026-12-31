import BOne.FindOption

/- Adapted from Word3/ResolveTrial.lean in W1 for the B1 integer design. -/

/-! One low-label trial: recover original input positions where present
    and check the signed digit equations before emitting any witness. -/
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

theorem Quick.guard {f : X → Summary} {P : X → Prop} [DecidablePred P]
    (h : Quick C f) (g : Tests C P) :
    Quick C (fun x => if P x then f x else Resolve.blank) := by
  apply Quick.under g
  · have e := C.enter P
    apply Quick.change (f:=fun x => f x.1)
    · exact ⟨e.value h.count,e.value h.weight,e.value h.test,fun k => e.value (h.field k)⟩
    exact fun x => by rw [ite_eq_left x.2]
  exact (Quick.blank _).change fun x => by rw [ite_eq_right x.2]

def pairAt (x : Instance) {d : ℕ} (b off : ℕ) (q : Carry.Pattern d) (j : Fin x.c)
    (a : Fin x.a) (v : Fin x.b) : Option Pair :=
  if good b off (x.C j) q (x.A a,x.B v) then some (x.A a,x.B v) else none

def tryAt (x : Instance) {d : ℕ} (b off : ℕ) (q : Carry.Pattern d) (j : Fin x.c)
    (a : Option (Fin x.a)) (v : Option (Fin x.b)) :=
  a.bind fun i => v.bind fun l => pairAt x b off q j i l

theorem trial_eq {x : Instance} {h l d b off : ℕ} (T : Tags p h l)
    (q : Carry.Pattern d) (j : Fin x.c) (e : Rank.Dig p h) (u : Rank.Dig p l) :
    trial (build x T) (T.target (x.C j)) e b off (x.C j) q u =
      tryAt x b off q j (findPos x.A T.left (e,u))
        (findPos x.B T.right (T.target (x.C j) - (e,u))) := by
  simp only [trial,build,dir_eq,tryAt]
  cases findPos x.A T.left (e,u) <;>
    cases findPos x.B T.right (T.target (x.C j) - (e,u)) <;> rfl

theorem try_both (x : Instance) {d : ℕ} (b off : ℕ) (q : Carry.Pattern d)
    (j : Fin x.c) (a : Fin x.a) (v : Fin x.b) :
    tryAt x b off q j (some a) (some v) = pairAt x b off q j a v := rfl

theorem award_pair (x : Instance) {d : ℕ} (b off : ℕ) (q : Carry.Pattern d)
    (j : Fin x.c) (a : Fin x.a) (v : Fin x.b) :
    (if good b off (x.C j) q (x.A a,x.B v) then record x (x.A a,x.B v) else blank)
      = award x (pairAt x b off q j a v) := by unfold pairAt; split <;> rfl

namespace Reads
variable (r : Reads C V) {j : (x : X) → Fin (V x).inst.c}
include r

theorem evaluate {a : (x : X) → Fin (V x).inst.a} {b : (x : X) → Fin (V x).inst.b}
    (hj : NatFast C (fun x => (j x).val))
    (ha : NatFast C (fun x => (a x).val)) (hb : NatFast C (fun x => (b x).val)) :
    Quick C (fun x => award (V x).inst
      (pairAt (V x).inst (V x).b (V x).off (V x).q (j x) (a x) (b x))) := by
  have u : Fast C (fun x => (V x).inst.A (a x)) := r.raw.colA C.self a ha
  have v : Fast C (fun x => (V x).inst.B (b x)) := r.raw.colB C.self b hb
  have z : Fast C (fun x => (V x).inst.C (j x)) := r.raw.colC C.self j hj
  have t := r.good_test u v z (fun x => (V x).u.ok.valuesA _) (fun x => (V x).u.ok.valuesB _)
    (fun x => (V x).u.ok.valuesC _)
  have h := r.read_record u v (fun _ => key_mem _ _) (fun _ => key_mem _ _)
  apply (Quick.guard h t).change
  intro x
  exact award_pair _ _ _ _ _ _ _

theorem try_at {a : (x : X) → Option (Fin (V x).inst.a)}
    {b : (x : X) → Option (Fin (V x).inst.b)}
    (hj : NatFast C (fun x => (j x).val)) (ha : Fast C (fun x => pos (a x)))
    (hb : Fast C (fun x => pos (b x))) :
    Quick C (fun x => award (V x).inst
      (tryAt (V x).inst (V x).b (V x).off (V x).q (j x) (a x) (b x))) := by
  apply optional (o:=a) ha
  · intro x h
    rw [h];rfl
  intro Y E π e i hi h1
  apply optional (o:=fun y => b (π y)) (e.value hb)
  · intro y h
    rw [h,h1];rfl
  intro Z F τ t l hl h2
  have g := e.chain t
  have q := (r.pull g).evaluate (j:=fun z => j (π (τ z))) (a:=fun z => i (τ z)) (b:=l)
    (g.nat hj) (t.nat hi) hl
  apply q.change
  intro z
  rw [h1,h2,try_both]

end Reads
end BOne.Resolve
