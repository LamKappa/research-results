import RealT4.Ray

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Det
variable {I X A Q : Type} [Fmt X] [Fmt A] [Fmt Q] {C : Context I X} {g : I → Grid}

def Eval.x2 {f : I → ℝ} (a : Eval C f) : Eval C (fun i => 2*f i) :=
  (a.plus a).change (fun _ => by ring)
def Eval.x6 {f : I → ℝ} (a : Eval C f) : Eval C (fun i => 6*f i) :=
  (a.x2.x2.plus a.x2).change (fun _ => by ring)
def Eval.x8 {f : I → ℝ} (a : Eval C f) : Eval C (fun i => 8*f i) :=
  a.x2.x2.x2.change (fun _ => by ring)
def Eval.x128 {f : I → ℝ} (a : Eval C f) : Eval C (fun i => 128*f i) :=
  a.x8.x8.x2.change (fun _ => by ring)

def Field.twice (f : Field C Q ℝ) : Field C Q ℝ where
  val i q := 2*f.val i q
  cpu D r h e _ q := (f.cpu D r h e q).x2
def Field.eight (f : Field C Q ℝ) : Field C Q ℝ where
  val i q := 8*f.val i q
  cpu D r h e _ q := (f.cpu D r h e q).x8

def anchorPoint (C : Context I X) (A : Type) [Fmt A] : Name C A :=
  (Field.self C (Row A)).k1.k2
def firstPoint (C : Context I X) : Name C Pt := (Field.self C (Row Pt)).k2.k1
def secondPoint (C : Context I X) : Name C Pt := (Field.self C (Row Pt)).k2.k2

/-- The +6t branch is a weak actual prefix plus a forward 8t ray. The
−6t branch is a strict actual prefix minus the reverse 8t ray. -/
def Dual.beforeCut (v : Dual C g) (p : Name C A) (e : Field C Q Mark) (closed : Bool) :
    Predicate C A Q :=
  let x := anchorPoint C A
  let t := e.k2.k2.eight
  let lt := v.order p x Q
  let le := v.weak p x Q
  let above := le.plus (v.rays x p t)
  let below := lt.minus (v.rays p x t)
  Form.pick e.k2.k1.k1 (Form.pick e.k2.k1.k2 above below) (if closed then le else lt)

theorem Dual.beforeCut_value (v : Dual C g) (p : Name C A) (e : Field C Q Mark)
    (closed : Bool) (i : I) (x y : Row A) (z : Q)
    (hc : fine (blocks (g i)) (block x y))
    (hp : fine (side (g i)) (pointOf p i x y))
    (ha : pointOf (anchorPoint C A) i x y = (e.val i z).1)
    (he : Certified (g i) (v.delta.ref i) (block x y) (e.val i z)) :
    (v.beforeCut p e closed).value i x y z =
      toLeft closed (value (g i) (block x y) (pointOf p i x y))
        (coordinate (g i) (block x y) (e.val i z)) := by
  have h₁ : fine (side (g i)) (pointOf (anchorPoint C A) i x y) := ha.symm ▸ he.1
  have hl := v.order_value p (anchorPoint C A) i x y z hc.1 hp.1 h₁.1
  have hw := v.weak_value p (anchorPoint C A) i x y z hc.1 hp.1 h₁.1
  have hr := v.rays_value (anchorPoint C A) p e.k2.k2.eight i x y z hc h₁ hp
  have hb := v.rays_value p (anchorPoint C A) e.k2.k2.eight i x y z hc hp h₁
  rw [← he.2.2 _ hp closed]
  cases closed <;> simp only [beforeCut,Form.pick_val,Form.minus_val,Form.plus_val,
    Bool.false_eq_true,ite_false,ite_true,hl,hw,hr,hb,ha] <;> rfl

abbrev Query := Probe Mark
def probed (C : Context I X) : Field C Query Window := (Field.self C Query).k1
def untilPos (C : Context I X) : Field C Query ℕ := (Field.self C Query).k2

def Dual.part (v : Dual C g) (e : Field C Query Mark) (closed : Bool) :
    Predicate C ℕ Query :=
  let p := rowK C
  ((v.beforeCut p e closed).times (v.prefix p (untilPos C))).anchor (probed C).k1 e.k1

theorem Dual.part_total (v : Dual C g) (i : I) (e : Field C Query Mark) (closed : Bool)
    (z : Query) (hc : fine (blocks (g i)) z.1.1) (hj : z.2 ≤ area (g i))
    (he : Certified (g i) (v.delta.ref i) z.1.1 (e.val i z)) :
    tally (rows (g i)) (rows (g i)) ((v.part e closed).value i) z =
      total (square (side (g i))) (fun p =>
        toLeft closed (Det.val (g i) z.1 p) (coordinate (g i) z.1.1 (e.val i z)) *
          indicator (ordinal (side (g i)) p < z.2)) := by
  unfold part rows
  rw [Form.anchor_total _ _ _ _ _ _ _ hc he.1]
  apply total_congr
  intro p hp
  let x := ((z.1.1.1,(e.val i z).1.1),p.1)
  let y := ((z.1.1.2,(e.val i z).1.2),p.2)
  have hx := square_mem.mp hp
  rw [Form.times_val]
  have ht := v.beforeCut_value (rowK C) e closed i x y z hc hx rfl he
  have test := v.prefix_val (rowK C) (untilPos C) i x y z hx hj
  exact congrArg₂ (·*·) ht test

def Dual.massForm (v : Dual C g) : Predicate C ℕ Query :=
  (v.part (probed C).k2.k2 false).minus (v.part (probed C).k2.k1 true)

theorem Dual.mass_total (v : Dual C g) (i : I) (z : Query)
    (ok : OK (g i) (v.delta.ref i) z.1) (hj : z.2 ≤ area (g i)) :
    (tally (rows (g i)) (rows (g i)) (v.massForm.value i) z).toNat =
      prefixSize (g i) z.1 z.2 := by
  have h : tally (rows (g i)) (rows (g i)) (v.massForm.value i) z =
      tally (rows (g i)) (rows (g i)) ((v.part (probed C).k2.k2 false).value i) z -
      tally (rows (g i)) (rows (g i)) ((v.part (probed C).k2.k1 true).value i) z := by
    simp only [massForm,tally,Form.minus_val,total_minus]
  rw [h,v.part_total i _ false z ok.geom.cell hj ok.right,
    v.part_total i _ true z ok.geom.cell hj ok.left,←total_minus]
  have hv := score_count (side (g i)) (lower (g i) z.1) (Det.upper (g i) z.1)
    (Det.val (g i) z.1) z.2 (square (side (g i)))
  simp only [scoreAt,sub_mul] at hv
  exact hv

end RealT4.Circuit
