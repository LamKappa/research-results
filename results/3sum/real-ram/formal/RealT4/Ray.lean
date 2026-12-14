import RealT4.NearForm

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Ordered RealT4.Det
variable {I X A Q : Type} [Fmt X] [Fmt A] [Fmt Q] {C : Context I X} {g : I → Grid}

abbrev Name (C : Context I X) (A : Type) [Fmt A] := Field C (Row A) ℕ
abbrev Predicate (C : Context I X) (A Q : Type) [Fmt A] [Fmt Q] :=
  Form C (Row A) (Row A) Q

def block {A : Type} (x y : Row A) : Pt := (x.1.1,y.1.1)

def Dual.rays (v : Dual C g) (p q : Name C A) (t : Field C Q ℝ) : Predicate C A Q :=
  v.direct (v.toView.deltaField false p q) (v.toView.deltaField true q p) t

theorem Dual.rays_value (v : Dual C g) (p q : Name C A) (t : Field C Q ℝ)
    (i : I) (x y : Row A) (z : Q) (hc : fine (blocks (g i)) (block x y))
    (hp : fine (side (g i)) (pointOf p i x y))
    (hq : fine (side (g i)) (pointOf q i x y)) :
    (v.rays p q t).value i x y z =
      ray (g i) (v.delta.ref i) (block x y) (pointOf p i x y) (pointOf q i x y) (t.val i z) := by
  have valid : Det.Valid (g i) (v.delta.ref i) (block x y) := ⟨v.delta.book i,hc⟩
  have ha : occurs (deltas (g i)) ((v.toView.deltaField false p q).val i x) :=
    gap_in false hc.1 hp.1 hq.1
  have hb : occurs (deltas (g i)) ((v.toView.deltaField true q p).val i y) :=
    gap_in true hc.2 hq.2 hp.2
  rw [rays,v.direct_val _ _ t i x y z ha hb]
  exact valid.directed hp hq _

def Dual.near (v : Dual C g) (p q : Name C A) (t : Field C Q ℝ) : Predicate C A Q :=
  ((v.rays p q t).plus (v.rays q p t)).plus
    (((v.order p q Q).compl).times ((v.order q p Q).compl))

theorem near_partition (g : Grid) (a : Axis) (c p q : Pt) (t : ℝ) (ht : 0≤t) :
    ray g a c p q t + ray g a c q p t +
      (1-indicator (value g c p < value g c q)) * (1-indicator (value g c q < value g c p)) =
        indicator (Det.dist g a c p q ≤ t) := by
  unfold ray
  rw [dist_symm g a c q p]
  rcases lt_trichotomy (value g c p) (value g c q) with h|h|h
  · simp [indicator,h,not_lt.mpr h.le]
  · have e : Det.dist g a c p q=0 := by simp [Det.dist,h]
    simp [indicator,h,e,ht]
  · simp [indicator,h,not_lt.mpr h.le]

theorem Dual.near_value (v : Dual C g) (p q : Name C A) (t : Field C Q ℝ)
    (i : I) (x y : Row A) (z : Q) (hc : fine (blocks (g i)) (block x y))
    (hp : fine (side (g i)) (pointOf p i x y)) (hq : fine (side (g i)) (pointOf q i x y))
    (ht : 0 ≤ t.val i z) :
    (v.near p q t).value i x y z =
      indicator (Det.dist (g i) (v.delta.ref i) (block x y) (pointOf p i x y)
        (pointOf q i x y) ≤ t.val i z) := by
  rw [near,Form.plus_val,Form.plus_val,Form.times_val,Form.compl_val,Form.compl_val,
    v.rays_value p q t i x y z hc hp hq,v.rays_value q p t i x y z hc hq hp,
    v.order_value p q i x y z hc.1 hp.1 hq.1,v.order_value q p i x y z hc.1 hq.1 hp.1]
  exact near_partition _ _ _ _ _ _ ht

def Field.cond (f : Field C Q Bool) : Field C Q ℤ where
  val i q := if f.val i q then 1 else 0
  cpu D r he env _ row := (f.cpu D r he env row).one

def Form.pick {B : Type} [Fmt B] (f : Field C Q Bool) (a b : Form C A B Q) : Form C A B Q :=
  let m := Form.weightQ A B f.cond
  (m.times a).plus (m.compl.times b)

@[simp] theorem Form.pick_val {B : Type} [Fmt B] (f : Field C Q Bool) (a b : Form C A B Q)
    (i : I) (x : A) (y : B) (z : Q) :
    (Form.pick f a b).value i x y z = if f.val i z then a.value i x y z else b.value i x y z := by
  simp only [pick,plus_val,times_val,compl_val,weightQ_val,Field.cond]
  cases f.val i z <;>simp

end RealT4.Circuit
