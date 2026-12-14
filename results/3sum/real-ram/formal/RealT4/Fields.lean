import RealT4.Separation

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine
variable {I X A B Q Y : Type} [Fmt X] [Fmt A] [Fmt B] [Fmt Q] [Fmt Y]
  {C : Context I X}

/-- A local feature may see the shared environment and one record. -/
structure Field (C : Context I X) (A Y : Type) [Fmt A] [Fmt Y] where
  val : I → A → Y
  cpu : ∀ {J E : Type} [Fmt E] (D : Context J E) (r : J → I)
    (_ht : ∀ j, D.level j=C.level (r j))
    (_env : Eval D (fun j => C.data (r j))) {x : J → A} (_row : Eval D x),
    Eval D (fun j => val (r j) (x j))

def Field.shared {f : I → Y} (A : Type) [Fmt A] (v : Eval C.unit f) : Field C A Y where
  val i _ := f i
  cpu D r he e _ _ := Eval.unitUse (C:=C) v D r he e

def Field.constant (C : Context I X) (A : Type) [Fmt A] (k : ℕ) : Field C A ℕ :=
  Field.shared (C:=C) A (C.unit.const k)
def Field.self (C : Context I X) (A : Type) [Fmt A] : Field C A A where
  val _ x := x
  cpu _ _ _ _ _ x := x

def Field.role (f : Field C A Edge) : Role C (fun _ => 1) A where
  atLevel i _ := f.val i
  emit D r he env _ _ _ _ x := f.cpu D r he env x

def Field.edge (a b : Field C A ℕ) (c : Field C A ℤ) : Field C A Edge where
  val i x := (a.val i x,b.val i x,c.val i x)
  cpu D r he env _ x := (a.cpu D r he env x).both
    ((b.cpu D r he env x).both (c.cpu D r he env x))

def Field.unitE (a b : Field C A ℕ) : Field C A Edge :=
  Field.edge a b (Field.shared (C:=C) A (C.unit.int 1))

def Form.atomic (a : Field C A Edge) (b : Field C B Edge) (q : Field C Q Edge) :
    Form C A B Q where
  n := fun _ => 1
  depth := C.unit.const 1
  small := Budget.const C.unit 1
  a := a.role
  b := b.role
  q := q.role

theorem Form.atomic_val (a : Field C A Edge) (b : Field C B Edge) (q : Field C Q Edge)
    (i : I) (x : A) (y : B) (z : Q) :
    (Form.atomic a b q).value i x y z = hit (a.val i x) (b.val i y) (q.val i z) := by
  simp [Form.value,Form.atomic,Field.role]

def oneEdge (C : Context I X) (A : Type) [Fmt A] : Field C A Edge :=
  Field.shared (C:=C) A ((C.unit.const 0).both ((C.unit.const 0).both (C.unit.int 1)))

def Form.matchL (B : Type) [Fmt B] (a : Field C A ℕ) (q : Field C Q ℕ) : Form C A B Q :=
  Form.atomic (a.unitE (.constant C A 0)) (oneEdge C B) (q.unitE (.constant C Q 0))
def Form.matchR (A : Type) [Fmt A] (b : Field C B ℕ) (q : Field C Q ℕ) : Form C A B Q :=
  Form.atomic (oneEdge C A) (b.unitE (.constant C B 0)) ((Field.constant C Q 0).unitE q)

@[simp] theorem Form.matchL_val (a : Field C A ℕ) (q : Field C Q ℕ)
    (i : I) (x : A) (y : B) (z : Q) :
    (Form.matchL B a q).value i x y z = if a.val i x=q.val i z then 1 else 0 := by
  rw [matchL,atomic_val]
  simp [hit,ask,contribution,Field.unitE,Field.edge,Field.constant,Field.shared,oneEdge]

@[simp] theorem Form.matchR_val (b : Field C B ℕ) (q : Field C Q ℕ)
    (i : I) (x : A) (y : B) (z : Q) :
    (Form.matchR A b q).value i x y z = if b.val i y=q.val i z then 1 else 0 := by
  rw [matchR,atomic_val]
  simp [hit,ask,contribution,Field.unitE,Field.edge,Field.constant,Field.shared,oneEdge]

def Form.weightL (B Q : Type) [Fmt B] [Fmt Q] (a : Field C A ℤ) : Form C A B Q :=
  Form.atomic (Field.edge (.constant C A 0) (.constant C A 0) a) (oneEdge C B) (oneEdge C Q)
def Form.weightR (A Q : Type) [Fmt A] [Fmt Q] (b : Field C B ℤ) : Form C A B Q :=
  Form.atomic (oneEdge C A) (Field.edge (.constant C B 0) (.constant C B 0) b) (oneEdge C Q)
def Form.weightQ (A B : Type) [Fmt A] [Fmt B] (q : Field C Q ℤ) : Form C A B Q :=
  Form.atomic (oneEdge C A) (oneEdge C B) (Field.edge (.constant C Q 0) (.constant C Q 0) q)

@[simp] theorem Form.weightL_val (a : Field C A ℤ) (i : I) (x : A) (y : B) (z : Q) :
    (Form.weightL B Q a).value i x y z = a.val i x := by
  rw [weightL,atomic_val]
  simp [hit,ask,contribution,Field.edge,Field.constant,Field.shared,oneEdge]
@[simp] theorem Form.weightR_val (b : Field C B ℤ) (i : I) (x : A) (y : B) (z : Q) :
    (Form.weightR A Q b).value i x y z = b.val i y := by
  rw [weightR,atomic_val]
  simp [hit,ask,contribution,Field.edge,Field.constant,Field.shared,oneEdge]
@[simp] theorem Form.weightQ_val (q : Field C Q ℤ) (i : I) (x : A) (y : B) (z : Q) :
    (Form.weightQ A B q).value i x y z = q.val i z := by
  rw [weightQ,atomic_val]
  simp [hit,ask,contribution,Field.edge,Field.constant,Field.shared,oneEdge]

end RealT4.Circuit
