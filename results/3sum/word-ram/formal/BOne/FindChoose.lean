import BOne.FindTable

/- Adapted from Word3/ResolveChoose.lean in W1 for the B1 integer design. -/

/-! One scan selects the first positive high count. Only after its
    result is in a real register is the independent low-label scan run. -/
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


def number {n : ℕ} (i : Fin n) : ℤ := (i.val:ℤ)+1

theorem pos_pick {n : ℕ} (i : Option (Fin n)) : pick number i = pos i := by
  cases i <;> rfl

theorem high_test {N : X → ℕ} {f : (x : X) → Fin (N x) → ℤ × ℤ}
    {i : (x : X) → Fin (N x)} (ht : Fast C (fun x => (f x (i x)).1)) :
    Fast C (fun x => ((positiveIndex (f x) (i x)).isSome.toNat:ℤ)) := by
  apply Fast.change ((Fast.const C 0).lt ht)
  intro x
  unfold positiveIndex boolNat
  split <;> simp_all

theorem high_item {N : X → ℕ} {f : (x : X) → Fin (N x) → ℤ × ℤ}
    {i : (x : X) → Fin (N x)} (ht : Fast C (fun x => (f x (i x)).1))
    (hi : NatFast C (fun x => (i x).val)) :
    Fast C (fun x => pick number (positiveIndex (f x) (i x))) := by
  have h : Tests C (fun x => 0 < (f x (i x)).1) := (Fast.const C 0).lt ht
  apply (Fast.ite h (Fast.add hi (Fast.const C 1)) (Fast.const C 0)).change
  intro x
  unfold positiveIndex
  split <;> rfl

variable {j : (x : X) → Fin (V x).inst.c}

namespace Reads
variable (r : Reads C V)
include r

theorem count_local (hj : NatFast C (fun x => (j x).val)) :
    Fill.Local C (fun x => p^(V x).h) (fun x i => ((V x).values (j x) i).1) :=
  fun {_ _ π} e i hi => (r.pull e).count (j:=fun y => j (π y)) (i:=i) (e.nat hj) hi

theorem weight_local (hj : NatFast C (fun x => (j x).val)) :
    Fill.Local C (fun x => p^(V x).h) (fun x i => ((V x).values (j x) i).2) :=
  fun {_ _ π} e i hi => (r.pull e).weight (j:=fun y => j (π y)) (i:=i) (e.nat hj) hi

theorem choose (hj : NatFast C (fun x => (j x).val)) :
    Linear C (fun x => p^(V x).h) (fun x =>
      pos (best (V x).inst (V x).b (V x).off (V x).q (j x) (V x).tags)) := by
  let f := fun x => (V x).values (j x)
  apply Linear.change (f:=fun x => pick number (Resolve.first (positiveIndex (f x)))) _
    (fun _ => pos_pick _)
  apply search (A:=fun x => Fin (p^(V x).h)) (probe:=fun x => positiveIndex (f x))
    (get:=fun _ => number) (r.high.capacity p)
  · intro Y E π e i hi
    exact high_test (f:=fun y => f (π y)) (i:=i) (r.count_local (j:=j) hj e i hi)
  intro Y E π e i hi
  exact high_item (f:=fun y => f (π y)) (i:=i) (r.count_local (j:=j) hj e i hi) hi

end Reads

theorem recover_ref (v : View T w) (j : Fin v.inst.c) (a : Bool) :
    pick (fun r => takeRef a (Select.getRef v.inst r))
      (first (trialAt v j (best v.inst v.b v.off v.q j v.tags))) =
    ref (highPart v.inst v.b v.off v.q j v.tags) a := by
  change pick _ (recover v.inst v.b v.off v.q j v.tags) =
    pick _ ((recover v.inst v.b v.off v.q j v.tags).map _)
  cases recover v.inst v.b v.off v.q j v.tags <;> rfl

namespace Ready
variable (s : Ready C V)
include s

theorem live (hj : NatFast C (fun x => (j x).val)) :
    Scan C (fun x => p^(V x).h+p^(V x).low)
      (fun x => highPart (V x).inst (V x).b (V x).off (V x).q (j x) (V x).tags) := by
  have r := s.data
  constructor
  · apply widen (L:=fun x => p^(V x).h) _ (fun _ => Nat.le_add_right ..)
    have t := signed_sum (f:=fun x i => ((V x).values (j x) i).1)
      (r.high.capacity p) (r.count_local (j:=j) hj)
    exact t.change (fun _ => by rw [highPart,Prod.fst_sum];rfl)
  · apply widen (L:=fun x => p^(V x).h) _ (fun _ => Nat.le_add_right ..)
    have t := signed_sum (f:=fun x i => ((V x).values (j x) i).2)
      (r.high.capacity p) (r.weight_local (j:=j) hj)
    exact t.change (fun _ => by rw [highPart,Prod.snd_sum];rfl)
  intro a
  apply chain (M:=fun x => p^(V x).low) (r.choose (j:=j) hj)
  intro Y E π e i
  have t := (s.pull e).search_low (i:=fun y =>
      best (V (π y)).inst (V (π y)).b (V (π y)).off (V (π y)).q (j (π y)) (V (π y)).tags)
    (j:=fun y => j (π y)) (e.nat hj) i a
  exact t.change (fun y => recover_ref (V (π y)) (j (π y)) a)

end Ready
end BOne.Resolve
