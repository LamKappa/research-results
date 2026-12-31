import BOne.JoinRows

/-! The two dictionary fields encode the full common key and the
delta separately. Equality tests are exact on both fields. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)

abbrev SmallKey (p m : ℕ) := Ax (H p m) (E p m) (U p m) × C p m
abbrev DiffKey (p m : ℕ) := Pt (H p m) (E p m) (U p m)
abbrev Key (p m n : ℕ) :=
  Ax (GridHigh p m n) (GridSite p m n) (GridFront p m n) × GridTail p m n

def digitsKey : Key p m n ≃ (Fin n → SmallKey p m) where
  toFun x i := (((x.1.1.1 i,x.1.1.2 i),x.1.2 i),x.2 i)
  invFun f := (axis (fun i => (f i).1),fun i => (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def number {A : Type} [Fintype A] (v : Fin n → A) :=
  (Numbering.vectors (Fintype.equivFin A) n v).val

theorem inject {A : Type} [Fintype A] : Function.Injective (number (A:=A) (n:=n)) :=
  fun _ _ h => (Numbering.vectors (Fintype.equivFin A) n).injective (Fin.ext h)

def key (x : Key p m n) := number (digitsKey x)
def diff (x : Certificate.PointAxis p m n) := number (points n x)

theorem key_inj : Function.Injective (key (p:=p) (m:=m) (n:=n)) :=
  inject.comp digitsKey.injective
theorem diff_inj : Function.Injective (diff (p:=p) (m:=m) (n:=n)) :=
  inject.comp (points n).injective

variable (D : Seven.Data p m n) (P : Certificate.Dye p m n)
    (d : ShiftWord p m J n) (t : Tag p m n)

abbrev parts := (T.pane d).data t

def left (i : Fin (length T d t)) :=
  let z := listing T d t i
  key ((parts T d t).lhs D P z.1 z.2)
def negative (i : Fin (length T d t)) :=
  diff ((parts T d t).leftDelta (listing T d t i).1)

def right (v : Seen T d t) (j : GridSite p m n) :=
  key ((parts T d t).rhs D P v j)
def omitKey (v : Seen T d t) :=
  diff (-(parts T d t).rightDelta v)

abbrev matchAt (v : Seen T d t) (j : GridSite p m n) :=
  Interval.eligible (left T D P d t) (negative T d t) (right T D P d t v j) (omitKey T d t v)

theorem match_iff (v : Seen T d t) (j : GridSite p m n) (i : Fin (length T d t)) :
    matchAt T D P d t v j i ↔
    (parts T d t).ok D P (listing T d t i).1 v j (listing T d t i).2 := by
  simp only [matchAt,Interval.eligible,left,negative,right,omitKey,SplitKeys.ok,
    key_inj.eq_iff,ne_eq,diff_inj.eq_iff]

def keep (v : Seen T d t) :=
  viable T.book D P (representative (looks T d t v))

theorem keep_iff (v : Seen T d t) (a : Missing T d t) :
    keep T D P d t v ↔ viable T.book D P (stitch T d t a v) := by
  unfold keep viable
  rw [←view_eq T d t a v,Screen.valid,Screen.read]

theorem valid_iff (v : Seen T d t) (j : GridSite p m n) (i : Fin (length T d t)) :
    keep T D P d t v ∧ matchAt T D P d t v j i ↔
      validKey T.book D P d ⟨t,(listing T d t i).1,v⟩ j (listing T d t i).2 := by
  rw [keep_iff T D P d t v (listing T d t i).1,match_iff]
  rfl

end BOne.Join
