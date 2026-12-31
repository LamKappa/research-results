import BOne.Block

/-!
Packing a row independently of the source. An injective placement of
bits suffices. Extra positions, noncanonical encodings and repeated
values of the tag map are permitted. The selected row is a function of
the row alone, needed in the same-site argument of §4.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne
open Finset Layout
variable {T I G A B H E U : Type} [AddCommGroup T] [AddCommGroup G]
    [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]
    [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]

def extend {R : Type} [AddCommMonoid R] (e : A ↪ I) (f : A → R) (i : I) : R :=
  ∑ a, if e a = i then f a else 0

theorem pull {R : Type} [AddCommMonoid R] (e : A ↪ I) (f : A → R)
    (w : I → Bool) : value (extend e f) w = value f (w ∘ e) := by
  unfold value extend
  have h (i : I) : (if w i then (∑ a, if e a = i then f a else 0) else 0) =
      ∑ a, if e a = i then (if w i then f a else 0) else 0 := by
    cases h : w i <;> simp
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single (e a)]
  · simp
  · intro i hi; simp [Ne.symm hi]

omit [Fintype I] in
theorem zero_outside {R : Type} [AddCommMonoid R] (e : A ↪ I) (f : A → R)
    {i : I} (hi : ∀ a, e a ≠ i) : extend e f i = 0 := by simp [extend,hi]

structure Placement (L : Layout T I G) (A B : Type) where
  row : T → A ↪ I
  src : T → B ↪ I
  row_mem : ∀ t a, row t a ∉ L.mask t
  src_mem : ∀ t b, src t b ∈ L.mask t

theorem placement (L : Layout T I G)
    (ha : ∀ t, Fintype.card A ≤ (L.mask t)ᶜ.card)
    (hb : ∀ t, Fintype.card B ≤ (L.mask t).card) : Nonempty (Placement L A B) := by
  have row (t : T) : Nonempty (A ↪ ↥((L.mask t)ᶜ)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe];exact ha t)
  have src (t : T) : Nonempty (B ↪ ↥(L.mask t)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe];exact hb t)
  exact ⟨⟨fun t => (row t).some.trans (Function.Embedding.subtype _),
    fun t => (src t).some.trans (Function.Embedding.subtype _),
    fun t a => mem_compl.mp ((row t).some a).property,
    fun t b => ((src t).some b).property⟩⟩

structure Payload (T A B H E U : Type) [Fintype A] [Fintype B] [AddCommGroup H]
    [AddCommGroup E] [AddCommGroup U] where
  base : T → Ax H E U
  first : A → Ax H E U
  second : B → H
  rows : ∀ r, ∃ t w, value first w + base t = r
  sources : Function.Surjective (value second)

namespace Placement
variable {L : Layout T I G} (P : Placement L A B) (D : Payload T A B H E U)

def code : L.Decoder H E U where
  base := D.base
  first t := extend (P.row t) D.first
  second t := extend (P.src t) D.second
  first_support t _ hi := zero_outside _ _ fun a e => P.row_mem t a (e.symm ▸ hi)
  second_support t _ hi := zero_outside _ _ fun b e => hi (e ▸ P.src_mem t b)

def write (t : T) (r : A → Bool) (y : B → Bool) (i : I) : Bool :=
  if i ∈ L.mask t then Function.extend (P.src t) y (fun _ => false) i
  else Function.extend (P.row t) r (fun _ => false) i

omit [Fintype I] [Fintype A] [Fintype B] in
theorem read_row (t : T) (r : A → Bool) (y : B → Bool) :
    P.write t r y ∘ P.row t = r := by
  funext a
  simp only [Function.comp_apply,write,ite_eq_right (P.row_mem t a)]
  exact (P.row t).injective.extend_apply _ _ _

omit [Fintype I] [Fintype A] [Fintype B] in
theorem read_src (t : T) (r : A → Bool) (y : B → Bool) :
    P.write t r y ∘ P.src t = y := by
  funext b
  simp only [Function.comp_apply,write,ite_eq_left (P.src_mem t b)]
  exact (P.src t).injective.extend_apply _ _ _

theorem decode (t : T) (r : A → Bool) (y : B → Bool) :
    (P.code D).point (t,P.write t r y) = (value D.first r + D.base t,value D.second y) := by
  simp only [Decoder.point,code,pull,read_row,read_src]

def chosen (D : Payload T A B H E U) (r : Ax H E U) := (D.rows r).choose
def word (p : Pt H E U) : Layout.Word T I :=
  (chosen D p.1,P.write (chosen D p.1) (D.rows p.1).choose_spec.choose (D.sources p.2).choose)

def block : Block L H E U where
  decode := P.code D
  put := P.word D
  inverse p := by
    rw [word,decode]
    exact Prod.ext (D.rows p.1).choose_spec.choose_spec (D.sources p.2).choose_spec
  same_tag _ _ _ := rfl
  same_row r a b i hi := by
    change i ∉ L.mask (chosen D r) at hi
    simp only [word,write,ite_eq_right hi]

end Placement
end BOne
