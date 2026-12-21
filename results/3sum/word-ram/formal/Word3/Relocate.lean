import Word3.Realize

/-! Execute a fixed procedure at a base supplied at run time. Logical
pointers stay relative throughout. Only real addresses are translated,
using ordinary instructions. Registers 1 through 8 belong to the caller
stub. Inputs are still read at their original addresses. -/
set_option autoImplicit false
namespace Word3.Ram.Relocate

def T : Temp := ⟨2,9⟩
def addr (i : Nat) : Term := .op .add (.reg 0) (.constant i)
def slot (i : Nat) : Term := .mem (addr i)
def pointer (i : Nat) : Term := .op .add (.reg 0) (slot i)
def destination : Instr → Term
  | .const i _ | .copy i _ | .input i _ | .load i _ | .bin i _ _ _ => addr i
  | .store i _ => pointer i
def value : Instr → Term
  | .const _ z => .constant z
  | .copy _ i | .store _ i => slot i
  | .input _ i => .port (slot i)
  | .load _ i => .mem (pointer i)
  | .bin _ f i j => .op f (slot i) (slot j)
def check (i : Nat) := T.assign 1 (slot i)

def program : Code → Code
  | .skip => .skip
  | .atom a => T.store (destination a) (value a)
  | .seq a b => .seq (program a) (program b)
  | .test i a b => .seq (check i) (.test 1 (program a) (program b))
  | .loop i a => .seq (check i) (.loop 1 (.seq (program a) (check i)))

structure Area (D : Device) (B s : Nat) : Prop where
  base : 9 ≤ B
  space : B+s ≤ D.words
  short : D.words ≤ D.limit

def view (B : Nat) (x : Store) : Store := fun i => x (B+i)
def saved (B : Nat) (x y : Store) := ∀ i, 9 ≤ i → i < B → y i = x i
structure Frame (B : Nat) (x m : Store) : Prop where
  base : x 0 = B
  cells : view B x = m

variable {D : Device} {B s i : Nat} {x y z m n : Store} {a : Instr}

theorem reads (f : Frame B x m) (i : Nat) : x (B+i) = m i := congrFun f.cells i

theorem saved.refl (B : Nat) (x : Store) : saved B x x := fun _ _ _ => rfl

theorem saved.trans (h : saved B x y) (k : saved B y z) : saved B x z :=
  fun i hi hj => (k i hi hj).trans (h i hi hj)

def Expr (D : Device) (x : Store) (e : Term) (v : Int) :=
  e.Ready D x 2 9 ∧ e.val D.input x = v

theorem address (r : Area D B s) (f : Frame B x m) (hi : i < s) :
    Expr D x (addr i) (B+i:Nat) := by
  obtain ⟨hB,hs,hw⟩ := r
  simp [Expr,addr,Term.val,Term.Ready,Op.eval,f.base,Term.External]
  omega

theorem reg (r : Area D B s) (f : Frame B x m) (fit : Fits D.limit m) (hi : i < s) :
    Expr D x (slot i) (m i) := by
  have u := address r f hi
  obtain ⟨hB,hs,hw⟩ := r
  unfold Expr slot
  rw [Term.Ready,Term.val,u.2,Int.toNat_natCast,reads f]
  exact ⟨⟨u.1,⟨by omega,by omega⟩,.inr (by omega),fit i⟩,rfl⟩

theorem ptr (r : Area D B s) (f : Frame B x m) (fit : Fits D.limit m)
    (hi : i < s) (h : 0 ≤ m i) (idx : (m i).toNat < s) :
    Expr D x (pointer i) (B+(m i).toNat:Nat) := by
  have z := reg r f fit hi
  obtain ⟨hB,hs,hw⟩ := r
  unfold Expr pointer
  rw [Term.Ready,Term.val,z.2,Term.val,f.base,Op.eval]
  constructor
  · exact ⟨⟨by omega,.inl (by decide),by rw [f.base];omega⟩,z.1,by omega⟩
  · simp only [Term.val, f.base, z.2, Op.eval];omega

theorem dest (r : Area D B s) (f : Frame B x m) (fit : Fits D.limit m)
    (ha : a.access s D.length m) :
    Expr D x (destination a) (B+a.dest m:Nat) := by
  cases a with
  | const i _ => exact address r f ha
  | store i j => exact ptr r f fit ha.1 ha.2.2.1 ha.2.2.2
  | _ => exact address r f ha.1

theorem answer (r : Area D B s) (f : Frame B x m) (fit : Fits D.limit m)
    (ha : a.access s D.length m) (hv : (a.value D.input m).natAbs ≤ D.limit) :
    Expr D x (value a) (a.value D.input m) := by
  cases a with
  | const i v => exact ⟨hv,rfl⟩
  | copy _ j => exact reg r f fit ha.2
  | store _ j => exact reg r f fit ha.2.1
  | input _ i =>
    have u := reg r f fit ha.2.1
    unfold Expr
    rw [value,Term.Ready,Term.val,u.2]
    exact ⟨⟨u.1,ha.2.2,hv⟩,rfl⟩
  | load _ i =>
    have u := ptr r f fit ha.2.1 ha.2.2.1 ha.2.2.2
    obtain ⟨hB,hs,hw⟩ := r
    have h := ha.2.2.2
    unfold Expr
    rw [value,Term.Ready,Term.val,u.2,Int.toNat_natCast,reads f]
    exact ⟨⟨u.1,⟨by omega,by omega⟩,.inr (by omega),hv⟩,rfl⟩
  | bin _ op i j =>
    have u := reg r f fit ha.2.1
    have v := reg r f fit ha.2.2
    unfold Expr
    rw [value,Term.Ready,Term.val,u.2,v.2]
    exact ⟨⟨u.1,v.1,hv⟩,rfl⟩

end Word3.Ram.Relocate
