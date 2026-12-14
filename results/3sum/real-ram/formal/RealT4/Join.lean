import RealT4.RowSum

/-!
A product term at a fixed level has three separately constructible records.
The two input factors carry (outer index, inner label, weight). The request
carries (left outer index, right outer index, weight). Its last weight is
applied only after the specified integer entry is read out.
-/
noncomputable section
namespace RealT4.Circuit
open RealT4.Machine

def ask (e : Edge) : AP.Ask := (e.1,e.2.1)
def hit (x y z : Edge) : ℤ := contribution x y (ask z) * z.2.2
def fuse (a b : Edge) : Edge :=
  (pairKey a.1 b.1,pairKey a.2.1 b.2.1,a.2.2*b.2.2)

theorem fuse_hit (a b c d e f : Edge) :
    hit (fuse a b) (fuse c d) (fuse e f) = hit a c e * hit b d f := by
  simp only [hit,contribution,ask,fuse,pairKey_eq]
  split_ifs <;> grind

def tally {A B Q : Type} (l : List A) (r : List B) (F : A → B → Q → ℤ) (q : Q) :=
  total l (fun a => total r (fun b => F a b q))

def kernel {A B Q : Type} (l : List A) (r : List B)
    (x : A → Edge) (y : B → Edge) (z : Q → Edge) (q : Q) :=
  tally l r (fun a b t => hit (x a) (y b) (z t)) q

theorem kernel_at {A B Q : Type} (l : List A) (r : List B)
    (x : A → Edge) (y : B → Edge) (z : Q → Edge) (q : Q) :
    kernel l r x y z q = dot (l.map x) (r.map y) (ask (z q)) * (z q).2.2 := by
  unfold kernel tally hit dot total
  simp only [List.map_map, Function.comp_def, List.sum_map_mul_right]

theorem total_fin {A : Type} (xs : List A) (n : ℕ) (g : ℕ → A → ℤ) :
    total xs (fun a => ∑ j ∈ Finset.range n, g j a) =
      ∑ j ∈ Finset.range n, total xs (g j) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons,ih,Finset.sum_add_distrib]

variable {I X A B Q : Type} [Fmt X] [Fmt A] [Fmt B] [Fmt Q]
  {C : Context I X} {n : I → ℕ}

/-- Polymorphism here is at program construction time. The role code sees a
public level and a single local record, together with the shared tables.
It cannot inspect another role's record. -/
structure Role (C : Context I X) (n : I → ℕ) (A : Type) [Fmt A] where
  atLevel : I → ℕ → A → Edge
  emit : ∀ {J E : Type} [Fmt E] (D : Context J E) (r : J → I)
     (_ht : ∀ j, D.level j = C.level (r j))
     (_env : Eval D (fun j => C.data (r j)))
     {t : J → ℕ} (_idx : Eval D t) (_bound : ∀ j, t j < n (r j))
     {x : J → A} (_row : Eval D x),
     Eval D (fun j => atLevel (r j) (t j) (x j))

structure Form (C : Context I X) (A B Q : Type) [Fmt A] [Fmt B] [Fmt Q] where
  n : I → ℕ
  depth : Eval C.unit n
  small : Tiny C n
  a : Role C n A
  b : Role C n B
  q : Role C n Q

def Form.value (F : Form C A B Q) (i : I) (a : A) (b : B) (q : Q) :=
  ∑ j ∈ Finset.range (F.n i), hit (F.a.atLevel i j a)
    (F.b.atLevel i j b) (F.q.atLevel i j q)

def Form.slice (F : Form C A B Q) (L : I → List A) (R : I → List B)
    (i : I) (j : ℕ) : Q → ℤ :=
  kernel (L i) (R i) (F.a.atLevel i j) (F.b.atLevel i j) (F.q.atLevel i j)

theorem Form.sum_eq (F : Form C A B Q) (L : I → List A) (R : I → List B) (i : I) (q : Q) :
    tally (L i) (R i) (F.value i) q = ∑ j ∈ Finset.range (F.n i), F.slice L R i j q := by
  unfold Form.value Form.slice kernel tally
  simp_rw [total_fin]

def Eval.fuse {a b : I → Edge} (f : Eval C a) (g : Eval C b) :
    Eval C (fun i => Circuit.fuse (a i) (b i)) :=
  (f.left.key g.left).both ((f.right.left.key g.right.left).both
    (f.right.right.iMul g.right.right))

def Role.map {l : I → List A} (p : Role C n A) (en : Eval C n) (data : Eval C l)
    (len : Budget C (fun i => (l i).length)) :
    Eval (codeEach C n en) (fun j => (l j.val.1).map (p.atLevel j.val.1 j.val.2)) := by
  let g := data.per en
  apply g.map ⟨len.k,fun i => len.le i.val.1⟩ (fun j => p.atLevel j.val.1 j.val.2)
  let D := g.items
  let e := D.use.left
  exact p.emit D (fun j => j.val.1.val.1) (fun _ => rfl) e.left e.right
    (fun j => j.val.1.property) D.use.right

end RealT4.Circuit
