import BOne.FrontConv

/-! Enumerate all physical rows, canonical or not. The input to the
score transform contains one coefficient per row and group element.
Only the source bits are summed into the local transform matrix.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace BOne
open Finset Layout

variable {T I G H E U : Type} [AddCommGroup T] [AddCommGroup G] [DecidableEq I]
  [Fintype I] [AddCommGroup H] [AddCommGroup E] [AddCommGroup U]
  {L : Layout T I G} {s : ℕ}

namespace Layout
abbrev Rows (L : Layout T I G) := Σ t, (↥((L.mask t)ᶜ) → Bool)
abbrev Other (L : Layout T I G) (r : L.Rows) := ↥(L.mask r.1) → Bool

def word (L : Layout T I G) (r : L.Rows) (x : L.Other r) : Word T I :=
  (r.1,fun i => if h : i ∈ L.mask r.1 then x ⟨i,h⟩ else r.2 ⟨i,mem_compl.mpr h⟩)
def row (L : Layout T I G) (w : Word T I) : L.Rows := ⟨w.1,fun i => w.2 i.1⟩
def other (L : Layout T I G) (w : Word T I) : L.Other (L.row w) := fun i => w.2 i.1

def splitWord (L : Layout T I G) : (Σ r, L.Other r) ≃ Word T I where
  toFun v := L.word v.1 v.2
  invFun w := ⟨L.row w,L.other w⟩
  left_inv v := by
    obtain ⟨⟨t,r⟩,x⟩ := v
    have a : (fun i : ↥((L.mask t)ᶜ) => (L.word ⟨t,r⟩ x).2 i.val) = r := by
      funext i
      simp only [word,dite_eq_right (mem_compl.mp i.property)]
    have b : (fun i : ↥(L.mask t) => (L.word ⟨t,r⟩ x).2 i.val) = x := by
      funext i
      simp only [word,dite_eq_left i.property]
    exact congrArg₂ (fun y z => (⟨⟨t,y⟩,z⟩ : Σ r, L.Other r)) a b
  right_inv w := by
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases hi : i ∈ L.mask w.1 <;> simp [word,row,other,hi]

def piSplit (L : Layout T I G) (s : ℕ) :
    (Σ r : Fin s → L.Rows, (i : Fin s) → L.Other (r i)) ≃ Screen.Words T I s :=
  (show (Σ r : Fin s → L.Rows, (i : Fin s) → L.Other (r i)) ≃
    (Fin s → Σ r, L.Other r) from
    { toFun := fun z i => ⟨z.1 i,z.2 i⟩
      invFun := fun a => ⟨fun i => (a i).1,fun i => (a i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (Equiv.piCongrRight fun _ => L.splitWord)

def layoutWords (L : Layout T I G) (r : Fin s → L.Rows) (x : (i : Fin s) → L.Other (r i)) :
    Screen.Words T I s := fun i => L.word (r i) (x i)

def blankRow (L : Layout T I G) (r : Fin s → L.Rows) : Screen.Words T I s :=
  L.layoutWords r (fun _ _ => false)

theorem fixed_row (L : Layout T I G) (r : Fin s → L.Rows) (x : (i : Fin s) → L.Other (r i)) (i : Fin s) :
    L.rowPart (L.layoutWords r x i) = L.rowPart (L.blankRow r i) := by
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases hj : j ∈ L.mask (r i).1 <;> simp [rowPart,layoutWords,blankRow,word,hj]

theorem row_bound [Fintype T] {h : ℕ} (hs : ∀ t, (L.mask t).card = h) :
    Fintype.card L.Rows = Fintype.card T * 2^(Fintype.card I-h) := by
  unfold Rows
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,card_compl,hs,
    sum_const,smul_eq_mul,card_univ]
end Layout

namespace Screen
variable (B : Block L H E U) {C : Type} [AddCommGroup C]
  (D : Input H E U C s) (P : Paint H E U C s) (π : (Fin s → U) →+ (Fin s → U))

theorem rows_only (r : Fin s → L.Rows) (x : (i : Fin s) → L.Other (r i)) :
    leftTest B D P π (L.layoutWords r x) ↔ leftTest B D P π (L.blankRow r) := by
  have hg : good B (L.layoutWords r x) ↔ good B (L.blankRow r) :=
    forall_congr' fun i => B.same_canonical (L.fixed_row r x i)
  have eq (i : Fin s) := B.decode.same_row (L.fixed_row r x i)
  have hr : (decode B (L.layoutWords r x)).1 = (decode B (L.blankRow r)).1 :=
    Prod.ext (Prod.ext (funext fun i => congrArg (fun q => q.1.1) (eq i))
      (funext fun i => congrArg (fun q => q.1.2) (eq i)))
      (funext fun i => congrArg Prod.snd (eq i))
  rw [leftTest,leftTest,hg,hr]

end Screen
end BOne
