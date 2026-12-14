import RealT4.Window

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board

variable {I X : Type} [Fmt X] {C : Context I X} {g : I → Grid}

def Eval.natural {a : I → ℤ} (f : Eval C a) : Eval C (fun i => (a i).toNat) :=
  f.pn.change (fun j => by unfold Circuit.pn; split <;> omega)

abbrev Counts (C : Context I X) := Form C (Row ℕ) (Row ℕ) Rectangle
def rowP (C : Context I X) : Field C (Row ℕ) ℕ := (Field.self C (Row ℕ)).k1.k2
def rowK (C : Context I X) : Field C (Row ℕ) ℕ := (Field.self C (Row ℕ)).k2
def posField (C : Context I X) : Field C Rectangle ℕ := (Field.self C Rectangle).k2
def cellField (C : Context I X) : Field C Rectangle Pt := (Field.self C Rectangle).k1.k1
def lField (C : Context I X) : Field C Rectangle Pt := (Field.self C Rectangle).k1.k2.k1
def uField (C : Context I X) : Field C Rectangle Pt := (Field.self C Rectangle).k1.k2.k2

def Index.ordPrefix (v : Index C g) : Counts C := v.prefix (rowK C) (posField C)
def Index.upperForm (v : Index C g) : Counts C :=
  ((v.order (rowK C) (rowP C) Rectangle).times v.ordPrefix).anchor (cellField C) (uField C)
def Index.lowerForm (v : Index C g) : Counts C :=
  ((v.weak (rowK C) (rowP C) Rectangle).times v.ordPrefix).anchor (cellField C) (lField C)
def Index.windowForm (v : Index C g) : Counts C := v.upperForm.minus v.lowerForm

def Index.total (_v : Index C g) (F : Counts C) (i : I) (q : Rectangle) : ℤ :=
  tally (rows (g i)) (rows (g i)) (F.value i) q

theorem Index.prefix_eval (v : Index C g) (i : I) (c e p : Pt) (q : Rectangle)
    (hp : fine (side (g i)) p) (hj : q.2 ≤ area (g i)) :
    v.ordPrefix.value i ((c.1,e.1),p.1) ((c.2,e.2),p.2) q =
        if ordinal (side (g i)) p < q.2 then 1 else 0 :=
  v.prefix_val (rowK C) (posField C) i _ _ q hp hj

theorem Index.upperCount (v : Index C g) (i : I) (q : Rectangle)
    (ho : Board.good (g i) q.1) (hj : q.2 ≤ area (g i)) :
    v.total v.upperForm i q = RealT4.total (square (side (g i)))
      (fun p => (if value (g i) q.1.1 p < hi (g i) q.1 then (1:ℤ) else 0) *
        (if ordinal (side (g i)) p < q.2 then 1 else 0)) := by
  unfold Index.total upperForm rows
  rw [Form.anchor_total _ _ _ _ _ _ _ ho.1 ho.2.2]
  apply total_congr
  intro p hp
  have hx := square_mem.mp hp
  rw [Form.times_val]
  change (v.order _ _ _).value i ((q.1.1.1,q.1.2.2.1),p.1) ((q.1.1.2,q.1.2.2.2),p.2) q *
     v.ordPrefix.value i ((q.1.1.1,q.1.2.2.1),p.1) ((q.1.1.2,q.1.2.2.2),p.2) q = _
  rw [v.prefix_eval i q.1.1 q.1.2.2 p q hx hj,
      v.order_value (rowK C) (rowP C) i ((q.1.1.1,q.1.2.2.1),p.1)
        ((q.1.1.2,q.1.2.2.2),p.2) q ho.1.1 hx.1 ho.2.2.1]
  rfl

theorem Index.lowerCount (v : Index C g) (i : I) (q : Rectangle)
    (ho : Board.good (g i) q.1) (hj : q.2 ≤ area (g i)) :
    v.total v.lowerForm i q = RealT4.total (square (side (g i)))
      (fun p => (if value (g i) q.1.1 p ≤ lo (g i) q.1 then (1:ℤ) else 0) *
        (if ordinal (side (g i)) p < q.2 then 1 else 0)) := by
  unfold Index.total lowerForm rows
  rw [Form.anchor_total _ _ _ _ _ _ _ ho.1 ho.2.1]
  apply total_congr
  intro p hp
  have hx := square_mem.mp hp
  rw [Form.times_val]
  change (v.weak _ _ _).value i ((q.1.1.1,q.1.2.1.1),p.1) ((q.1.1.2,q.1.2.1.2),p.2) q *
     v.ordPrefix.value i ((q.1.1.1,q.1.2.1.1),p.1) ((q.1.1.2,q.1.2.1.2),p.2) q = _
  rw [v.prefix_eval i q.1.1 q.1.2.1 p q hx hj,
      v.weak_value (rowK C) (rowP C) i ((q.1.1.1,q.1.2.1.1),p.1)
        ((q.1.1.2,q.1.2.1.2),p.2) q ho.1.1 hx.1 ho.2.1.1]
  rfl

theorem Index.count_value (v : Index C g) (i : I) (q : Rectangle)
    (ho : Board.good (g i) q.1) (hj : q.2 ≤ area (g i)) :
    (v.total v.windowForm i q).toNat = cumulative (g i) q.1 q.2 := by
  have he : v.total v.windowForm i q = v.total v.upperForm i q - v.total v.lowerForm i q := by
    unfold Index.total windowForm
    simp only [tally, Form.minus_val,total_minus]
  rw [he,v.upperCount i q ho hj, v.lowerCount i q ho hj, ← total_minus,← window_score]
  congr 1
  apply total_congr
  intro p _
  rw [scoreAt,sub_mul]

def Index.count {qs : I → List Rectangle} (v : Index C g) (t : Eval C qs)
    (bt : Budget C (fun i => (qs i).length))
    (hs : ∀ i, ∀ q ∈ qs i, Board.good (g i) q.1 ∧ q.2 ≤ area (g i)) :
    Eval C (fun i => (qs i).map (fun q => cumulative (g i) q.1 q.2)) := by
  let b := v.amt.down (b:=fun i => (rows (g i)).length) (by simp)
  let h := v.windowForm.compute v.room v.δ v.pos v.all v.all t b b bt
  let z := h.map (bt.down (by simp)) (fun _ n => n.toNat) h.items.use.right.natural
  refine z.change ?_
  intro i
  rw [List.map_map]
  exact List.map_congr_left (fun q hq => v.count_value i q (hs i q hq).1 (hs i q hq).2)

end RealT4.Circuit
