import RealT4.Stack

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Ordered

variable {I J X Y A : Type} [Fmt X] [Fmt Y] [Fmt A] {C : Context I X}
  {g : I → Grid} {src : I → Block}

theorem Catalog.book (v : Catalog C src) (i : I) :
    Det.Book (src i) (v.ref i) := ⟨v.items i,rfl,v.perm i,v.ok i,v.length i⟩

def Eval.cutPos {u j : I → ℕ} (x : Eval C u) (p : Eval C (fun i => 2^(j i))) :
    Eval C (fun i => Sep.splitAt (u i) (j i)) :=
  let z := (x.div p).div (C.const 2)
  (((((C.const 2).mul z).add (C.const 1)).mul p).sub (C.const 1)).change (fun i => by
    rw [Sep.splitAt,Sep.region,Sep.shrink];rfl)

def Eval.arm {v : I → Axis} {x : I → ℝ} {j : I → ℕ} (a : Eval C v)
    (ht : Tiny C (fun i => (v i).1)) (f : Eval C x)
    (p : Eval C (fun i => 2^(j i))) : Eval C (fun i => Det.arm (v i) (x i) (j i)) :=
  let k := (a.low ht f).cutPos (j:=j) p
  (f.minus (a.atD ht k f.zeroItem).left).abs

def Catalog.localArm (v : Catalog C src) (f : Field C A ℝ) : Field v.width.turn A ℝ where
  val p x := Det.arm (v.ref p.val.1) (f.val p.val.1 x) p.val.2
  cpu := by
    intro L E inst D r he env x row
    let π := fun j => (r j).val.1
    let table := Eval.unitUse (C:=C) v.table D π he env.left
    let p := v.width.power D π he env.right (fun j => (r j).property)
    let z := f.cpu D π he env.left row
    exact table.arm (j:=fun j => (r j).val.2)
      (Tiny.pull (C:=C) (D:=D) π he v.width.small) z p

def Catalog.armInput (v : Catalog C src) (f : Eval C src)
    (b : Budget C (fun i => (src i).length)) :
    Eval C (fun i =>
      (src i ×ˢ List.range (v.width.n i)).map (fun t => (Det.arm (v.ref i) t.1.1 t.2,0))) := by
  let w := v.width
  let e := (Eval.free (C:=C) w.get).range w.small.budget
  let cost := b.times w.small
  let data := f.product e b (cost.down (by simp))
  apply data.map (cost.down (by simp [List.length_product]))
  let D := data.items
  let r := fun (p : Items (fun i => src i ×ˢ List.range (w.n i))) => p.val.1
  let env := D.use.left
  let val := D.use.right
  let tbl := Eval.unitUse (C:=C) v.table D r (fun _ => rfl) env
  have h : ∀ j, (D.data j).2.2 < w.n (r j) := by
    intro j
    exact List.mem_range.mp (List.mem_product.mp j.property).2
  let pow := w.power D r (fun _ => rfl) val.right h
  exact (tbl.arm (j:=fun j => (D.data j).2.2)
    (Tiny.pull (C:=C) (D:=D) r (fun _ => rfl) w.small) val.left.left pow).both (D.const 0)

def Index.arms (v : Index C g) :
    Eval C (fun i => Det.arms (g i) (v.delta.ref i)) :=
  v.δ.zeroItem.cons (v.delta.armInput v.deltas v.deltaCost)

def Index.armCost (v : Index C g) :
    Budget C (fun i => (Det.arms (g i) (v.delta.ref i)).length) :=
  ((v.deltaCost.times v.delta.width.small).add (Budget.const C 1)).down (by
    intro i; simp [Det.arms,Catalog.ref,vec,List.length_product])

structure Dual (C : Context I X) (g : I → Grid) extends Index C g where
  catalog : Catalog C (fun i => Det.arms (g i) (delta.ref i))
  pairs : Budget C (fun i => (double (g i)).length)

def Dual.pull (v : Dual C g) (D : Context J Y) (q : J → I)
    (e : ∀ j, D.level j=C.level (q j)) (hv : ∀ j, D.vol j=C.vol (q j))
    (env : Eval D.unit (fun j => C.data (q j))) : Dual D (fun j => g (q j)) :=
  ⟨v.toIndex.pull D q e hv env,v.catalog.pull D q e env,
     ⟨v.pairs.k,fun j => by rw [e,hv];exact v.pairs.le _⟩⟩

def Dual.allPairs (v : Dual C g) : Eval C (fun i => double (g i)) :=
  v.fixed.product v.board (v.slots.down (by simp))
    (v.pairs.down (by simp [double,List.length_product]))

end RealT4.Circuit
