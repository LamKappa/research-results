import BOne.FindReady

/- Adapted from Word3/ResolveLookup.lean in W1 for the B1 integer design. -/

/-! Checked lookups also handle complements outside the permitted
    input interval. A missing key and an actual key of weight zero
    are distinguished by the one-based first-position index. -/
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

variable {N B : X → ℕ} {v : (x : X) → Fin (N x) → ℤ} {a : Y → ℤ}

theorem within {z : X → ℤ} {s : X → ℕ} (hz : Fast C z) (hs : NatFast C s) :
    Tests C (fun x => (z x).natAbs ≤ s x) := by
  have ha : Tests C (fun x => (s x:ℤ) < z x) := Fast.lt hs hz
  have hb : Tests C (fun x => z x < (0:ℤ) - (s x:ℤ)) :=
    hz.lt ((Fast.const C 0).sub hs)
  exact (ha.not.and hb.not).change (by intro;omega)

theorem absent {n : ℕ} {v : Fin n → ℤ} {a : ℤ} (h : a ∉ keys v) :
    Source.position v a = 0 := by
  unfold Source.position
  cases e : representative v a with
  | none => rfl
  | some i =>
    exact False.elim (h (mem_keys.mpr ⟨i,by simpa using List.find?_some e⟩))

theorem first_safe (d : Source.First C κ v B) (e : Embeds E C π) (ha : Fast E a) :
    Fast E (fun y => Source.position (v (π y)) (a y)) := by
  let P := fun y => (a y).natAbs ≤ C.n (π y)^κ
  have h : Tests E P := within ha (e.nat (d.col.scale.pow κ))
  apply Fast.cases h
  · exact Source.read_index d (e.chain (E.enter P)) ((E.enter _).value ha)
      (fun y => y.property)
  · apply (Fast.const _ 0).change
    intro y
    symm
    apply absent
    intro hk
    obtain ⟨i,hi⟩ := mem_keys.mp hk
    apply y.property
    unfold P
    rw [←hi]
    exact d.col.bound _ _

theorem member (d : Source.First C κ v B) (e : Embeds E C π) (ha : Fast E a) :
    Tests E (fun y => a y ∈ keys (v (π y))) := by
  have t : Tests E (fun y => 0 < Source.position (v (π y)) (a y)) :=
    (Fast.const E 0).lt (first_safe d e ha)
  exact t.change (fun _ => Source.position_present)

theorem position_value {n : ℕ} {v : Fin n → ℤ} {a : ℤ} (h : a ∈ keys v) :
    ∃ i, v i = a ∧ Source.position v a = (i.val:ℤ)+1 := by
  obtain ⟨i,hi,hv⟩ := rep_ok h
  exact ⟨i,hv,by rw [Source.position,hi]⟩

theorem in_range (d : Source.Column C κ v) {x : X} {a : ℤ}
    (h : a ∈ keys (v x)) : a.natAbs ≤ C.n x^κ := by
  obtain ⟨i,rfl⟩ := mem_keys.mp h
  exact d.bound _ _

theorem index_of {i : (y : Y) → Fin (N (π y))} (d : Source.First C κ v B)
    (e : Embeds E C π) (ha : Fast E a)
    (hi : ∀ y, Source.position (v (π y)) (a y) = ((i y).val : ℤ)+1) :
    NatFast E (fun y => (i y).val) :=
  ((first_safe d e ha).sub (Fast.const E 1)).change (fun y => by rw [hi,add_sub_cancel_right])

theorem ref_value (x : Instance) {r : Accounting.Pair}
    (h₁ : r.1 ∈ keys x.A) (h₂ : r.2 ∈ keys x.B) :
    Select.getRef x r = (Source.position x.A r.1, Source.position x.B r.2) := by
  obtain ⟨i,hi,_⟩ := rep_ok h₁
  obtain ⟨j,hj,_⟩ := rep_ok h₂
  simp only [Select.getRef,Source.position,hi,hj]

end BOne.Resolve
