import RealT4.Binary

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Ordered

variable {I J X Y Z : Type} [Fmt X] [Fmt Y] [Fmt Z] {C : Context I X}
  {D : Context J Z} {y : I → Y}

def Eval.reuse (f : Eval C y) (q : J → I) (g : Eval D (fun j => C.data (q j)))
    (e : ∀ j, D.level j = C.level (q j)) (hc : ∀ j, C.vol (q j) ≤ D.vol j) :
    Eval D (fun j => y (q j)) :=
  g.thenDo (f.pre q (fun j => Prod.ext (e j) rfl) hc)

def Eval.repeatUse (f : Eval C y) {n : I → ℕ} (d : Eval C n)
    {v : I → ℕ → Z} (s : StateOK C n v) :
    Eval (d.rounds s C.vol) (fun p => y p.val.1) :=
  f.reuse (D:=d.rounds s C.vol) (fun p : Turns n => p.val.1) (d.rounds s C.vol).use.left (fun _ => rfl) (fun _ => le_rfl)

def Tiny.repeatUse {y n : I → ℕ} (f : Tiny C y) (d : Eval C n)
    {v : I → ℕ → Z} (s : StateOK C n v) :
    Tiny (d.rounds s C.vol) (fun p => y p.val.1) :=
  ⟨f.k,fun p => f.le p.val.1⟩

/-- A variable-length immutable array stores the depth, length, and a root. -/
abbrev Vec (Y : Type) := ℕ × ℕ × Machine.Tree Y
def vec (h : ℕ) (xs : List Y) : Vec Y := (h,xs.length,indexed h xs)
def get (v : Vec Y) (i : ℕ) (d : Y) := Machine.Tree.fetch v.1 i v.2.2 d

omit [Fmt Y] in
theorem get_eq {xs : List Y} {h : ℕ} (hx : xs.length ≤ 2^h) (d : Y)
    {i : ℕ} (hi : i < xs.length) : get (vec h xs) i d = xs[i] := indexed_at xs d hx hi

def Eval.array {xs : I → List Y} (f : Eval C xs) (b : Budget C (fun i => (xs i).length))
    (w : Short C C.vol) (k : ℕ) (h : ∀ i, (xs i).length ≤ words (C.level i) k) :
    Eval C (fun i => vec (addr (C.level i) k) (xs i)) :=
  (C.address k).both ((f.len b w).both (f.indexTable b k h))

def Eval.atD {vs : I → Vec Y} {j : I → ℕ} {d : I → Y}
    (v : Eval C vs) (h : Tiny C (fun i => (vs i).1)) (b : Eval C j) (z : Eval C d) :
    Eval C (fun i => get (vs i) (j i) (d i)) :=
  v.left.fetch h b v.right.right z

def Eval.sort {xs : I → Block} (f : Eval C xs) (b : Budget C (fun i => (xs i).length))
    {d : I → ℕ} (p : Eval C d) (h : Tiny C d) :
    Eval C (fun i => sorted (d i) (xs i)) := by
  let t := ((Budget.const C 300).add (b.times (Budget.const C.unit 250))).add
    (((Budget.const C 75).add (b.times (Budget.const C.unit 500))).times h)
  refine (p.both f).chip sortP _
    (t.down (b:=fun i => 300+250*(xs i).length+d i*(75+500*(xs i).length)) ?_)
    p.bounded (fun _ => sort_runs _ le_rfl)
  intro i; apply le_of_eq;ring

def Eval.ascend {xs : I → Block} (f : Eval C xs) (b : Budget C (fun i => (xs i).length))
    (w : Short C C.vol) (k : ℕ) (h : ∀ i, (xs i).length ≤ words (C.level i) k) :
    Eval C (fun i => vec (addr (C.level i) k) (sorted (addr (C.level i) k) (xs i))) := by
  let g := f.sort b (C.address k) (addressCost _ _)
  apply g.array _ w k
  · intro i; rw [(stage_perm _ _).length_eq]; exact h _
  · exact b.down (fun _ => (stage_perm _ _).length_eq.le)

end RealT4.Circuit
