import DD.Weave.Corrections
import DD.Weave.Guide
import DD.Weave.Reverse
namespace DD.Weave
open KSum Early Price Budget Tile Tile.Kind Twig
noncomputable section

def supplement (a : Job) (b : Geo) :=
  if a.ty == Z then (Price.δ + (if a.j == C then Price.e else 0))*b.H -
    Price.δ₃*max 0 (a.power b) else
    if a.j == C then (9/100)*min b.z b.v + (19/1000)*b.v else 0

variable {V ι : Type} [DecidableEq V] {A : World V ι}
   {c : Site V} {z : V} {t : BTree V} {p w : ℝ}

def noiseFee (A : World V ι) (p : ℝ) (c : Site V) (t : BTree V) (w : ℝ) :=
  if tag A p c.tree == Z then windowPay A c t w else 0

def deposits (A : World V ι) (p : ℝ) (c : Site V) (z : V) (t : BTree V) (w : ℝ) :=
  phase A c.tree p (single A c z t w).high (single A c z t w).low

namespace Wire
variable (r : Wire A c z t w)
include r

theorem flag_eq (p : ℝ) (n : Note) :
    ((unaryCase A p c t w n).j == C) = Late.cherry t :=
  Bool.eq_iff_iff.mpr ⟨fun y => r.flag (p:=p) n (beq_iff_eq.mp y),(uses_cherry A p t).mpr⟩

theorem price_low (p : ℝ) (n : Note) :
    let a := unaryCase A p c t w n
    let b := ray c t w n
    a.ty = Z →
      supplement a b ≤ diffOne b (discount A p c.tree) (discount A p t) +
        (δ-massLow (A.rate c.tree))*Late.space t +
        (if Late.cherry t then e*t.near else 0) + δ*Late.distance t + D*excess t.near w := by
  intro a b m
  have t1 : tag A p c.tree = Z := m
  have f := bracket r.head.part p
  have s := take_one a (r.geom n) f.1 f.2
    (f:=discount A p t) (fun e => compare_low r.child r.lone.sub e) (fun e => ite_eq_right e)
  have h : b.H = t.near + excess t.near w := by
    change top (Late.near t w) (slack t w) = _
    linarith only [(arm_eq t w).2]
  have z := mul_nonneg f.1 (Late.distance_nn r.child.legal)
  have y := mul_nonneg f.1 (excess0 t.near w)
  have diff : discount A p c.tree = massLow (A.rate c.tree) := ite_eq_left t1
  have u : (a.j == C) = Late.cherry t := r.flag_eq p n
  change δ*b.H-δ₃*max 0 (a.power b) ≤ diffOne b _ _ + _*b.H at s
  rw [supplement,ite_eq_left (beq_iff_eq.mpr m),u,h,Late.space,←diff,D]
  rw [h] at s
  split <;> linarith only [s,z,y,mul_nonneg e_pos.le (excess0 t.near w)]

theorem high_off (p : ℝ) (n : Note) (d : tag A p c.tree ≠ Z) :
    diffOne (ray c t w n) (discount A p c.tree) (discount A p t) = 0 := by
  have h : tag A p c.tree = N := by
    rw [major_tag A p (show Inner c.tree from trivial) r.nonpair] at d ⊢
    split <;> simp_all
  simp [diffOne,discount,r.highChild h,d]

theorem income (p : ℝ) (n : Note) :
    let a := unaryCase A p c t w n
    let b := ray c t w n
    supplement a b + noiseFee A p c t w + succession A c t w a + utility A c z t w ≤
      deposits A p c z t w + diffOne b (discount A p c.tree) (discount A p t) +
        (if a.ty == Z then δ else 0)*Late.distance t + D*excess t.near w := by
  intro a b
  have q : tag A p c.tree = a.ty := rfl
  rw [deposits,phase_value (show Inner c.tree from trivial) r.nonpair,noiseFee,q,succession]
  by_cases l : a.ty = Z
  · have ac := r.price_low p n l
    simp only [beq_iff_eq,l,ite_true,single,day,nights,Funds.add,uniform,Late.low]
    change supplement a b ≤ diffOne b _ _ + _ + _ + _ + _ at ac
    split_ifs at ac ⊢ <;> linarith only [ac]
  · have u : (a.j == C) = Late.cherry t := r.flag_eq p n
    have f : diffOne b (discount A p c.tree) (discount A p t) = 0 := r.high_off p n l
    rw [supplement,u,f]
    have e0 := mul_nonneg (add_nonneg δ_pos.le e_pos.le) (excess0 t.near w)
    change 0 ≤ D*excess t.near w at e0
    simp only [ite_eq_right (mt beq_iff_eq.mp l),single,day,nights,Funds.add,uniform,Late.high]
    have z1 : b.z = c.z := rfl
    have v1 : b.v = slack t w := rfl
    rw [z1,v1]
    split <;> linarith only [e0]

end Wire
end
end DD.Weave
