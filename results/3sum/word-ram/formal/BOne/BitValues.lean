import BOne.Layout
import BOne.Windows

/-! A direct realization of the split decoder for every tag and
displacement, including noncanonical bit strings. -/
noncomputable section
set_option autoImplicit false
namespace BOne.Layout
open Finset Word3.Orbit
open scoped Classical

variable {T I G : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I] [Fintype I]
  (L : Layout T I G) {d : G} {t : T}

def fill (m : L.Free d t) (z : L.View d t) : I → Bool :=
  merge (L.mask t) (L.next d t) z.val.1 z.val.2 m

def hidden (m : L.Free d t) (i : I) :=
  if h : i ∈ L.mask t \ L.next d t then m ⟨i,h⟩ else false

def clear (z : L.View d t) : I → Bool := L.fill (fun _ => false) z

omit [Fintype I] in
theorem hidden_at (m : L.Free d t) {i : I} (h : i ∉ L.mask t \ L.next d t) :
    L.hidden m i = false := by simp [hidden,h]

theorem expand_at (m : L.Free d t) (z : L.View d t) (i : I) :
    (L.hidden m i = false ∧ L.fill m z i = L.clear z i) ∨
    (L.clear z i = false ∧ L.fill m z i = L.hidden m i) := by
  by_cases h : i ∈ L.mask t \ L.next d t
  · right
    let k : ↥(L.mask t \ L.next d t) := ⟨i,h⟩
    exact ⟨merge_free _ _ _ _ (fun _ => false) k,
      (merge_free _ _ _ _ m k).trans (by simp [hidden,k,h])⟩
  · left
    refine ⟨L.hidden_at m h,?_⟩
    by_cases ha : i ∈ L.mask t
    · have hb : i ∈ L.next d t := by
        by_contra hn
        exact h (mem_sdiff.mpr ⟨ha,hn⟩)
      exact (merge_right _ _ z m ⟨i,hb⟩).trans
        (merge_right _ _ z (fun _ => false) ⟨i,hb⟩).symm
    · exact (merge_left _ _ z m ⟨i,mem_compl.mpr ha⟩).trans
        (merge_left _ _ z (fun _ => false) ⟨i,mem_compl.mpr ha⟩).symm

def value {A : Type} [AddCommMonoid A] (f : I → A) (w : I → Bool) :=
  ∑ i, if w i then f i else 0

theorem expand {A : Type} [AddCommMonoid A] (f : I → A) (r : I → I)
    (m : L.Free d t) (z : L.View d t) :
    value f (L.fill m z ∘ r) =
    value f (L.hidden m ∘ r) + value f (L.clear z ∘ r) := by
  unfold value
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases L.expand_at m z (r i) with ⟨h,e⟩|⟨h,e⟩ <;> simp [h,e]

theorem same_values {A : Type} [AddCommMonoid A] (f : I → A) (r : I → I)
    (m : L.Free d t) (z : L.View d t)
    (h : ∀ i, r i ∈ L.mask t \ L.next d t → f i = 0) :
    value f (L.fill m z ∘ r) = value f (L.clear z ∘ r) := by
  rw [L.expand]
  suffices hh : value f (L.hidden m ∘ r) = 0 by rw [hh,zero_add]
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : r i ∈ L.mask t \ L.next d t
  · simp [h _ hi]
  · simp [hidden,hi]

variable {H E U : Type} [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]

structure Decoder (L : Layout T I G) (H E U : Type)
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U] where
  base : T → Ax H E U
  first : T → I → Ax H E U
  second : T → I → H
  first_support : ∀ t i, i ∈ L.mask t → first t i = 0
  second_support : ∀ t i, i ∉ L.mask t → second t i = 0

namespace Decoder
variable {L : Layout T I G} (D : Decoder L H E U)

def point (w : Word T I) : Pt H E U :=
  (value (D.first w.1) w.2 + D.base w.1, value (D.second w.1) w.2)

def parts (d : G) (t : T) : SplitKeys H E U (L.Free d t) (L.View d t) where
  row z := value (D.first t) (L.clear z) + D.base t
  source z := value (D.second (L.shift d+t)) (L.clear z ∘ (L.turn d).symm)
  l m := value (D.first (L.shift d+t)) (L.hidden m ∘ (L.turn d).symm)
  l₀ m := value (D.second t) (L.hidden m)
  r z := value (D.first (L.shift d+t)) (L.clear z ∘ (L.turn d).symm) + D.base (L.shift d+t)
  r₀ z := value (D.second t) (L.clear z)

theorem old (m : L.Free d t) (z : L.View d t) :
    D.point (L.pack d ⟨t,m,z⟩) = (D.parts d t).old m z := by
  have he := L.same_values (D.first t) id m z
    (fun i hi => D.first_support t i (mem_sdiff.mp hi).1)
  have hs := L.expand (D.second t) id m z
  change D.point (t,L.fill m z) = _
  simp only [point,SplitKeys.old,parts,Function.comp_id] at he hs ⊢
  rw [he,hs]

theorem new (m : L.Free d t) (z : L.View d t) :
    D.point (L.move d (L.pack d ⟨t,m,z⟩)) = (D.parts d t).new m z := by
  have he := L.same_values (D.second (L.shift d+t)) (L.turn d).symm m z (by
    intro i hi
    apply D.second_support
    have hh := (mem_sdiff.mp hi).2
    rw [L.next_mem,Equiv.apply_symm_apply] at hh
    exact hh)
  change D.point (L.shift d + t, L.fill m z ∘ (L.turn d).symm) = _
  simp only [point,SplitKeys.new,parts]
  rw [he,L.expand,add_assoc]

end Decoder
end BOne.Layout
