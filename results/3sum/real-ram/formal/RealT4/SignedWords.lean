import RealT4.Ranks

noncomputable section
namespace RealT4.Circuit

def pn (x : ℤ) := if x<0 then 0 else x.natAbs
def nn (x : ℤ) := if x<0 then x.natAbs else 0
theorem decompose (x : ℤ) : (pn x:ℤ)-nn x=x := by
  unfold pn nn;split <;>omega

def pairKey (x y : ℕ) := (x+y)*(x+y)+x

theorem pairKey_eq {x y z w : ℕ} : pairKey x y = pairKey z w ↔ x=z ∧ y=w := by
  constructor
  · intro he
    unfold pairKey at he
    rcases lt_trichotomy (x+y) (z+w) with h|h|h
    · nlinarith [Nat.mul_le_mul h h]
    · rw [h] at he;omega
    · nlinarith [Nat.mul_le_mul h h]
  · rintro ⟨rfl,rfl⟩;rfl

variable {I X : Type} [Machine.Fmt X] {C : Context I X} {a b : I → ℤ}

def Eval.pn (f : Eval C a) : Eval C (fun i => Circuit.pn (a i)) :=
  (f.neg.branch (C.const 0) f.mag).change (fun _ => by simp [Circuit.pn])
def Eval.nn (f : Eval C a) : Eval C (fun i => Circuit.nn (a i)) :=
  (f.neg.branch f.mag (C.const 0)).change (fun _ => by simp [Circuit.nn])
def Context.int (C : Context I X) (n : ℤ) : Eval C (fun _ => n) :=
  ((C.const (pn n)).diff (C.const (nn n))).change (fun _ => decompose n)
def Eval.iAdd (f : Eval C a) (g : Eval C b) : Eval C (fun i => a i+b i) :=
  ((f.pn.add g.pn).diff (f.nn.add g.nn)).change (fun i => by
    have := decompose (a i)
    have := decompose (b i)
    omega)
def Eval.iSub (f : Eval C a) (g : Eval C b) : Eval C (fun i => a i-b i) :=
  ((f.pn.add g.nn).diff (f.nn.add g.pn)).change (fun i => by
    have := decompose (a i)
    have := decompose (b i)
    omega)
def Eval.iMul (f : Eval C a) (g : Eval C b) : Eval C (fun i => a i*b i) :=
  (((f.pn.mul g.pn).add (f.nn.mul g.nn)).diff
     ((f.pn.mul g.nn).add (f.nn.mul g.pn))).change (fun i => by
      push_cast
      conv => rhs;rw [← decompose (a i),← decompose (b i)]
      ring)
def Eval.iCast {n : I → ℕ} (f : Eval C n) : Eval C (fun i => (n i:ℤ)) :=
  (f.diff (C.const 0)).change (by simp)

def Context.bool (C : Context I X) (b : Bool) : Eval C (fun _ => b) :=
  if he : b=true then ((C.const 0).eq (C.const 0)).change (by intro; simp [he])
  else ((C.const 0).lt (C.const 0)).change (by intro; simp [he])

variable {f g : I → Bool}

def Eval.and (a : Eval C f) (b : Eval C g) : Eval C (fun i => f i && g i) :=
  (a.branch b (C.bool false)).change (fun i => by cases f i <;> rfl)
def Eval.or (a : Eval C f) (b : Eval C g) : Eval C (fun i => f i || g i) :=
  (a.branch (C.bool true) b).change (fun i => by cases f i <;> rfl)
def Eval.one (a : Eval C f) : Eval C (fun i => if f i then (1:ℤ) else 0) :=
  a.branch (C.int 1) (C.int 0)
def Eval.key {x y : I → ℕ} (a : Eval C x) (b : Eval C y) :
    Eval C (fun i => pairKey (x i) (y i)) :=
  ((a.add b).mul (a.add b)).add a

end RealT4.Circuit
