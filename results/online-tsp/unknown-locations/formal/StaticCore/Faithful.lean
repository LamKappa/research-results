import StaticCore.TreeLiteral
import StaticCore.ServiceFree
namespace OnlineRTSP.Bit
open Stack
variable {A B : Type}

class Faithful (A : Type) [Codec A] : Prop where
  inj : ∀ {x y : A}, encode x=encode y → x=y

instance natFaith : Faithful Nat where
  inj := by
    intro x y e
    change chain ((binary x).map bit) = chain ((binary y).map bit) at e
    have j : ∀ a b : Bits, chain (a.map bit)=chain (b.map bit) → a=b := by
      intro a
      induction a with
      | nil => intro b h;cases b <;> first | rfl | contradiction
      | cons z u ih =>
        intro b h
        cases b with
        | nil => contradiction
        | cons w v =>
          obtain ⟨zz,el⟩ := Expr.node.inj h
          have k : z=w := by cases z <;> cases w <;> first | rfl | contradiction
          rw [k,ih v el]
    have h := congrArg unLittle (j _ _ e)
    rwa [binary_correct,binary_correct] at h

instance finCode (m : Nat) : Codec (Fin m) := ⟨fun i => encode i.val⟩
instance finFaith (m : Nat) : Faithful (Fin m) where
  inj := fun {_ _} h => Fin.ext (Faithful.inj (A:=Nat) h)

instance boolFaith : Faithful Bool where
  inj := by intro x y h;cases x <;> cases y <;> first | rfl | contradiction

instance prodFaith [Codec A] [Codec B] [Faithful A] [Faithful B] : Faithful (A×B) where
  inj := by
    intro x y e
    obtain ⟨u,v⟩ := Expr.node.inj e
    exact Prod.ext (Faithful.inj u) (Faithful.inj v)

instance listFaith [Codec A] [Faithful A] : Faithful (List A) where
  inj := by
    intro l
    induction l with
    | nil => intro y h;cases y <;> first | rfl | contradiction
    | cons a l ih =>
      intro y e
      cases y with
      | nil => contradiction
      | cons b r =>
        obtain ⟨u,v⟩ := Expr.node.inj e
        rw [Faithful.inj (x:=a) (y:=b) u,ih (y:=r) v]

instance optFaith [Codec A] [Faithful A] : Faithful (Option A) where
  inj := by
    intro x y h
    cases x <;> cases y <;> first | rfl | contradiction | exact congrArg some (Faithful.inj (Expr.node.inj h).1)

instance intFaith : Faithful Int where
  inj := by
    intro x y h
    have e : signMag x=signMag y := Faithful.inj h
    have p := congrArg (fun z => fromSign z.1 z.2) e
    simpa only [signMag,unsigned_abs] using p

instance ratFaith : Faithful Rat where
  inj := by
    intro x y h
    have e : parts x=parts y := Faithful.inj h
    have p := congrArg (fun z => Rat.divInt z.1 z.2) e
    simpa only [parts,Rat.num_divInt_den] using p

end OnlineRTSP.Bit
