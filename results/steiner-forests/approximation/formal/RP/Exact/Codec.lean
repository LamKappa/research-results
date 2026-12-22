import RP.SF167.Constants
import Mathlib.Data.Finset.Sort
import Mathlib.Data.ZMod.Basic

/-! Explicit short lexicographic keys. A tuple concatenates its fields
with a length tag. Lists never repeatedly apply a quadratic pairing. -/
class QCode (α : Type) where
  word : α → List ℚ
  sep : Function.Injective word

namespace QCode
variable {α β : Type}
def link (x y : List ℚ) := (x.length : ℚ) :: (x ++ y)

theorem link_eq {x y x' y' : List ℚ} :
    link x y=link x' y' ↔ x=x' ∧ y=y' := by
  constructor
  · intro he
    obtain ⟨hl',ht⟩ := List.cons.inj he
    have hl : x.length=x'.length := by exact_mod_cast hl'
    have hx := congrArg (List.take x.length) ht
    simp only [List.take_left] at hx
    rw [hl,List.take_left] at hx
    subst x'
    exact ⟨rfl,List.append_cancel_left ht⟩
  rintro ⟨rfl,rfl⟩;rfl

instance codeFin (n : ℕ) : QCode (Fin n) where
  word i := [(i.val:ℚ)]
  sep := fun _ _ h => Fin.ext (Nat.cast_injective (R:=ℚ) (List.cons.inj h).1)

instance codeNat : QCode ℕ where
  word i := [(i:ℚ)]
  sep := fun _ _ h => Nat.cast_injective (R:=ℚ) (List.cons.inj h).1

instance codeBit : QCode (ZMod 2) where
  word i := [(i.val:ℚ)]
  sep := fun _ _ h => ZMod.val_injective 2 (Nat.cast_injective (R:=ℚ) (List.cons.inj h).1)

instance codeRat : QCode ℚ where
  word i := [i]
  sep := fun _ _ h => (List.cons.inj h).1

instance codePair [QCode α] [QCode β] : QCode (α × β) where
  word x := link (word x.1) (word x.2)
  sep := by
    intro x y he
    obtain ⟨h1,h2⟩ := link_eq.mp he
    exact Prod.ext (sep h1) (sep h2)

instance codeSum [QCode α] [QCode β] : QCode (α ⊕ β) where
  word x := match x with
    | .inl a => 0::word a
    | .inr b => 1::word b
  sep := by
    rintro (a|b) (a'|b') h
    · exact congrArg Sum.inl (sep (List.cons.inj h).2)
    · have he := (List.cons.inj h).1;norm_num at he
    · have he := (List.cons.inj h).1;norm_num at he
    · exact congrArg Sum.inr (sep (List.cons.inj h).2)

instance codeOption [QCode α] : QCode (Option α) where
  word x := match x with
    | none => []
    | some a => 0::word a
  sep := by
    rintro (_|a) (_|b) h
    · rfl
    · contradiction
    · contradiction
    · exact congrArg some (sep (List.cons.inj h).2)

instance codeSub [QCode α] {p : α → Prop} : QCode (Subtype p) where
  word x := word x.val
  sep := fun _ _ h => Subtype.ext (sep h)

instance codeSigma [QCode α] {γ : α → Type} [∀ i, QCode (γ i)] : QCode (Sigma γ) where
  word x := link (word x.1) (word x.2)
  sep := by
    rintro ⟨a,b⟩ ⟨x,y⟩ he
    obtain ⟨h1,h2⟩ := link_eq.mp he
    have ha : a=x := sep h1
    subst x
    have hb : b=y := sep h2
    rw [hb]

section
variable [QCode α]
def concat : List α → List ℚ
  | [] => []
  | a::l => link (word a) (concat l)

theorem concat_inj : Function.Injective (concat (α:=α)) := by
  intro l r
  induction l generalizing r with
  | nil => cases r <;> simp [concat,link]
  | cons a l ih =>
    cases r with
    | nil => simp [concat,link]
    | cons b t =>
      rw [concat,concat,link_eq]
      exact fun h => congrArg₂ List.cons (sep h.1) (ih h.2)

instance codeList : QCode (List α) := ⟨concat,concat_inj⟩
end
end QCode

namespace Finset
variable {α β : Type} [QCode α] {x : α}

def serial (U : Finset α) : List α :=
  letI := LinearOrder.lift' (QCode.word (α:=α)) QCode.sep
  U.sort

@[simp] theorem mem_serial {U : Finset α} : x ∈ U.serial ↔ x ∈ U := by
  unfold serial;exact mem_sort _
@[simp] theorem nodup_serial (U : Finset α) : U.serial.Nodup := by
  unfold serial;exact sort_nodup _ _
@[simp] theorem length_serial (U : Finset α) : U.serial.length=U.card := by
  unfold serial;simp
@[simp] theorem serial_toFinset [DecidableEq α] (U : Finset α) : U.serial.toFinset=U := by
  ext;simp
@[simp] theorem serial_eq_nil {U : Finset α} : U.serial=[] ↔ U=∅ := by
  rw [← List.length_eq_zero_iff,length_serial,card_eq_zero]
@[simp] theorem serial_singleton (i : α) : ({i} : Finset α).serial=[i] := by
  unfold serial;simp
@[simp] theorem serial_empty : (∅ : Finset α).serial=[] := serial_eq_nil.mpr rfl
@[simp] theorem serial_sum [AddCommMonoid β] (U : Finset α) (f : α → β) :
    (U.serial.map f).sum=∑ i ∈ U, f i := by
  classical
  rw [← List.sum_toFinset _ (nodup_serial _),serial_toFinset]

instance codeFinset : QCode (Finset α) where
  word U := QCode.word U.serial
  sep := by
    intro a b h
    have he : a.serial = b.serial := QCode.sep h
    ext;rw [← mem_serial,← mem_serial (U:=b),he]

instance codeFunction [Fintype α] [QCode β] : QCode (α → β) where
  word f := QCode.word (univ.serial.map f)
  sep := by
    intro f g he
    have hh : univ.serial.map f=univ.serial.map g := QCode.sep he
    funext i
    exact List.map_inj_left.mp hh i (mem_serial.mpr (mem_univ _))
end Finset
