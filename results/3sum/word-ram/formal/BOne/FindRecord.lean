import BOne.FindGood

/- Adapted from Word3/ResolveRecord.lean in W1 for the B1 integer design. -/

/-! Compute original positional multiplicities, signed grouped products
    and one-based index fields from the exact seven input dictionaries. -/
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

open Accounting

def keyIndex {n : ℕ} {v : Fin n → ℤ} {a : ℤ} (h : a ∈ keys v) : Fin n :=
  ⟨(Source.position v a - 1).toNat,by
    obtain ⟨i,_,he⟩ := position_value h
    rw [he,add_sub_cancel_right,Int.toNat_natCast]
    exact i.isLt⟩

theorem keyIndex_ok {n : ℕ} {v : Fin n → ℤ} {a : ℤ} (h : a ∈ keys v) :
    v (keyIndex h) = a ∧ Source.position v a = ((keyIndex h).val:ℤ)+1 := by
  obtain ⟨i,hi,he⟩ := position_value h
  have hz : keyIndex h = i := Fin.ext (by simp [keyIndex,he])
  rw [hz]
  exact ⟨hi,he⟩

theorem test_cases {P Q : X → Prop} [DecidablePred P] [DecidablePred Q]
    (h : Tests C P)
    (yes : Tests (C.under P) (fun x => Q x.1))
    (no : Tests (C.under fun x => ¬P x) (fun x => Q x.1)) : Tests C Q :=
  NatFast.cases h yes no

theorem test_false {P : X → Prop} [DecidablePred P] (h : ∀ x, ¬ P x) : Tests C P :=
  (Tests.truth C False).change (fun x => iff_of_false id (h x))

namespace Reads
variable (r : Reads C V) {a b : X → ℤ}
include r

theorem keyA (ha : Fast C a) : Tests C (fun x => a x ∈ keys (V x).inst.A) :=
  member (π:=fun x => (V x).u) (Setup.firstA T w) r.banks ha

theorem keyB (hb : Fast C b) : Tests C (fun x => b x ∈ keys (V x).inst.B) :=
  member (π:=fun x => (V x).u) (Setup.firstB T w) r.banks hb

theorem singleA (ha : Fast C a) :
    Tests C (fun x => a x ∈ Labels.singles (keys (V x).inst.A) (V x).tags.left) := by
  let P := fun x => a x ∈ keys (V x).inst.A
  apply test_cases (P:=P) (r.keyA ha)
  · let e := C.enter P
    let i := fun y : {x // P x} => keyIndex y.2
    have hi := index_of (π:=fun y : {x // P x} => (V y.1).u) (i:=i) (Setup.firstA T w) (r.banks.chain e) (e.value ha)
      (fun y => (keyIndex_ok y.2).2)
    have f := (r.pull e).flagA (i:=i) hi
    have t := f.eq (NatFast.const _ 0)
    apply Tests.change (P:=fun y : {x // P x} =>
      (Labels.collides (keys (V y.1).inst.A) (V y.1).tags.left
        ((V y.1).inst.A (i y))).toNat = 0) t
    intro y
    have hx : a y.1 ∈ keys (V y.1).inst.A := y.2
    rw [Labels.mem_singles,and_iff_right hx,show (V y.1).inst.A (i y) = a y.1 from (keyIndex_ok hx).1]
    simp
  exact test_false (fun x h => x.2 (Labels.mem_singles.mp h).1)

theorem read_record (ha : Fast C a) (hb : Fast C b)
    (h₁ : ∀ x, a x ∈ keys (V x).inst.A) (h₂ : ∀ x, b x ∈ keys (V x).inst.B) :
    Quick C (fun x => record (V x).inst (a x,b x)) := by
  have la : ∀ x, (a x).natAbs ≤ (V x).off := fun x =>
    in_range (x:=(V x).u) (Setup.firstA T w).col (h₁ x)
  have lb : ∀ x, (b x).natAbs ≤ (V x).off := fun x =>
    in_range (x:=(V x).u) (Setup.firstB T w).col (h₂ x)
  have c₁ := Source.read_sum (Setup.countA T w) r.banks ha la 0 (fun _ _ => by simp [Setup.onesA])
  have c₂ := Source.read_sum (Setup.countB T w) r.banks hb lb 0 (fun _ _ => by simp [Setup.onesB])
  have m₁ := Source.read_sum (Setup.weightA T w) r.banks ha la w (fun x => x.ok.weightsA)
  have m₂ := Source.read_sum (Setup.weightB T w) r.banks hb lb w (fun x => x.ok.weightsB)
  refine ⟨c₁.mul c₂,m₁.mul m₂,Fast.const _ 1,?_⟩
  have f₁ := first_safe (Setup.firstA T w) r.banks ha
  have f₂ := first_safe (Setup.firstB T w) r.banks hb
  have he (x : X) := ref_value (V x).inst (r:=(a x,b x)) (h₁ x) (h₂ x)
  intro side
  cases side
  · exact f₁.change (fun x => (congrArg Prod.fst (he x)).symm)
  exact f₂.change (fun x => (congrArg Prod.snd (he x)).symm)

end Reads
end BOne.Resolve
