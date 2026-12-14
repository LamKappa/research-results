import RealT4.Filter

noncomputable section
namespace RealT4.Circuit
open RealT4.Board RealT4.Colour RealT4.Ordered RealT4.Machine

variable {I X : Type} [Fmt X] {C : Context I X}

def Context.palette (C : Context I X) : Eval C (fun _ => Colour.palette) :=
  Eval.literalList C (fun z : Roles => (C.const z.1).both
    ((C.const z.2.1).both (C.const z.2.2))) Colour.palette

def paintCost (C : Context I X) : Tiny C (fun i => (paints (C.level i)).length) :=
  (((Tiny.level C).times (Tiny.level C.unit)).times (Budget.const C.unit.unit 24)).down
    (fun _ => (paint_size _).le)

def Context.paints (C : Context I X) : Eval C (fun i => Colour.paints (C.level i)) := by
  let a := C.h.range (Tiny.level C).budget
  let b := (Tiny.level C).budget.times (Tiny.level C)
  let pairs := a.product a ((Tiny.level C).budget.down (by simp)) (b.down (by simp))
  exact pairs.product C.palette (b.down (fun _ => (square_len _).le))
    ((paintCost C).budget.down (fun i => (List.length_product _ _).symm.le))

def Eval.readBit {x k : I → ℕ} (f : Eval C x) (z : Eval C k) (h : ∀ i, k i < C.level i) :
    Eval C (fun i => Colour.bit (x i) (k i)) :=
  (f.div (z.pow2 ((Tiny.level C).down (fun i => (h i).le))
    ⟨1,fun i => Nat.pow_le_pow_right (by decide)
      (show k i ≤ (C.level i+1)*1 by have := h i;omega)⟩)).mod (C.const 2)

def Eval.colour {x : I → ℕ} {m : I → Pt} (f : Eval C x) (z : Eval C m)
    (h : ∀ i, fine (C.level i) (m i)) : Eval C (fun i => Colour.colour (m i) (x i)) :=
  ((f.readBit z.left (fun i => (h i).1)).mul (C.const 2)).add
    (f.readBit z.right (fun i => (h i).2))

variable {xs : I → Block} {p : I → Paint}

def Batch.group {z : I → ℕ} (f : Batch C xs) (t : Eval C.unit p) (v : Eval C.unit z)
    (ht : ∀ i, p i ∈ paints (C.level i)) :
    Batch C (fun i => Colour.group (p i) (z i) (xs i)) := by
  let lab := f.eval.items.use.right.right
  let masks := Eval.localAt (C:=C) t f
  let pat := Eval.localAt (C:=C) v f
  let key := lab.colour masks.left (fun j => (paint_mem.mp (ht j.val.1)).1)
  let pred := fun i (a : Item) => decide (Colour.colour (p i).1 a.2 = z i)
  exact ⟨f.eval.filter f.cost pred (key.eq pat),f.cost.down (fun _ => List.length_filter_le _ _)⟩

def Batch.divide (f : Batch C xs) (t : Eval C.unit p)
    (ht : ∀ i, p i ∈ paints (C.level i)) :
    Eval C (fun i => Colour.split (xs i) (p i)) := by
  let a := f.group t t.right.left ht
  let b := f.group t t.right.right.left ht
  let c := f.group t t.right.right.right ht
  let u := c.eval.items.use.right
  let negated := c.map (fun _ => Colour.flip) (u.left.toggle.both u.right)
  exact a.eval.both (b.eval.both negated.eval)

end RealT4.Circuit
