import RealT4.Device

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Ordered RealT4.Board

variable {I X A Q Y J : Type} [Fmt X] [Fmt A] [Fmt Q] [Fmt Y]
  {C : Context I X} {g : I → Grid} {src : I → Block}

structure Index (C : Context I X) (g : I → Grid) extends Device C g where
  delta : Catalog C (fun i => Board.deltas (g i))

def Index.pull (v : Index C g) (D : Context J Y) (q : J → I)
    (e : ∀ j, D.level j=C.level (q j)) (hv : ∀ j, D.vol j=C.vol (q j))
    (env : Eval D.unit (fun j => C.data (q j))) : Index D (fun j => g (q j)) :=
  ⟨v.toDevice.pull D q e hv env,v.delta.pull D q e env⟩

def Device.make (v : Device C g) :
    Index (sortedProgram v.deltas v.deltaCost v.room).also g := by
  let b := sortedProgram v.deltas v.deltaCost v.room
  exact ⟨v.pull b.also id (fun _ => rfl) (fun _ => rfl) b.also.unit.use.left,
    sortedCatalog v.deltas v.deltaCost v.room⟩

def Catalog.keyField (v : Catalog C src) (a : Field C A ℝ) : Field C A ℕ where
  val i x := v.code i (a.val i x)
  cpu := by
    intro J E inst D r he env x row
    let t := Eval.unitUse (C:=C) v.table D r he env
    exact t.low (Tiny.pull (C:=C) (D:=D) r he v.width.small) (a.cpu D r he env row)

def Catalog.ceilField (v : Catalog C src) (a : Field C A ℝ) : Field C A ℕ where
  val i x := v.ceiling i (a.val i x)
  cpu := by
    intro J E inst D r he env x row
    let t := Eval.unitUse (C:=C) v.table D r he env
    exact t.high (Tiny.pull (C:=C) (D:=D) r he v.width.small) (a.cpu D r he env row)

def Field.k1 {Y Z : Type} [Fmt Y] [Fmt Z] (f : Field C A (Y × Z)) : Field C A Y where
  val i x := (f.val i x).1
  cpu D r he env _ row := (f.cpu D r he env row).left
def Field.k2 {Y Z : Type} [Fmt Y] [Fmt Z] (f : Field C A (Y × Z)) : Field C A Z where
  val i x := (f.val i x).2
  cpu D r he env _ row := (f.cpu D r he env row).right

def Field.slotPair (f q : Field C A ℕ) : Field C A ℕ where
  val i x := pairKey (f.val i x) (q.val i x)
  cpu D r he env _ row := (f.cpu D r he env row).key (q.cpu D r he env row)

def View.deltaField (v : View C g) (r : Bool) (a b : Field C (Row A) ℕ) :
    Field C (Row A) ℝ where
  val i x := Board.gap (g i) r x.1.1 (a.val i x) (b.val i x)
  cpu := by
    intro J E inst D q he env x row
    let da := a.cpu D q he env row
    let db := b.cpu D q he env row
    let u := v.localTake r D q he env row.left.left da
    let w := v.localTake r D q he env row.left.left db
    exact u.left.minus w.left

def Index.order (v : Index C g) (a b : Field C (Row A) ℕ) (Q : Type) [Fmt Q] :
    Form C (Row A) (Row A) Q :=
  Form.ltAB v.delta.width
    (v.delta.keyField (v.toView.deltaField false a b))
    (v.delta.keyField (v.toView.deltaField true b a)) Q

def Index.weak (v : Index C g) (a b : Field C (Row A) ℕ) (Q : Type) [Fmt Q] :
    Form C (Row A) (Row A) Q :=
  Form.ltAB v.delta.width
    (v.delta.keyField (v.toView.deltaField false a b))
    (v.delta.ceilField (v.toView.deltaField true b a)) Q

def pointOf (f : Field C (Row A) ℕ) (i : I) (x y : Row A) : Pt := (f.val i x,f.val i y)

theorem Index.order_value (v : Index C g) (a b : Field C (Row A) ℕ)
    (i : I) (x y : Row A) (q : Q) (hx : x.1.1 < blocks (g i))
    (ha : a.val i x < side (g i)) (hb : b.val i x < side (g i)) :
    (v.order a b Q).value i x y q =
      if value (g i) (x.1.1,y.1.1) (pointOf a i x y) <
         value (g i) (x.1.1,y.1.1) (pointOf b i x y) then 1 else 0 := by
  rw [order,Form.ltAB_val _ _ _ _ _ _ _ (v.delta.code_lt _ _)]
  have he := v.delta.compare i (y:=gap (g i) true y.1.1 (b.val i y) (a.val i y))
     (gap_in false hx ha hb)
  simp only [Catalog.keyField,View.deltaField,he,val_lt,pointOf]

theorem Index.weak_value (v : Index C g) (a b : Field C (Row A) ℕ)
    (i : I) (x y : Row A) (q : Q) (hx : x.1.1 < blocks (g i))
    (ha : a.val i x < side (g i)) (hb : b.val i x < side (g i)) :
    (v.weak a b Q).value i x y q =
      if value (g i) (x.1.1,y.1.1) (pointOf a i x y) ≤
         value (g i) (x.1.1,y.1.1) (pointOf b i x y) then 1 else 0 := by
  rw [weak,Form.ltAB_val _ _ _ _ _ _ _ (v.delta.ceil_lt _ _)]
  have he := v.delta.atMost i (y:=gap (g i) true y.1.1 (b.val i y) (a.val i y))
     (gap_in false hx ha hb)
  simp only [Catalog.keyField,Catalog.ceilField,View.deltaField,he,val_le,pointOf]

end RealT4.Circuit
