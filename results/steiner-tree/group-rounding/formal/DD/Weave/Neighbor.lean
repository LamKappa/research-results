import DD.Weave.BasicSide
namespace DD.Weave
open Price KSum Twig Early Budget Tile Tile.Kind
noncomputable section

def cx (a : Job) := if a.ty == Z then 2*e else 54/100*e
theorem bounds_cx (a : Job) : 0 ≤ cx a ∧ cx a ≤ D := by
  have y := Price.cross_lower.2.2.2.2.2
  rw [cx];split <;> constructor <;> linarith [e_pos]

variable {V ι : Type} [DecidableEq V] {A : World V ι}
    {c : Site V} {a : Job} {b : Geo} {t y : BTree V} {w g v : ℝ}

theorem across_limit (m : A.Region y) (_vn : 0 ≤ v) (t : BTree V) (w : ℝ) :
    let r := Late.near y v
    let f := slack y v
    min (top r f) (max 0 (slack t w-face r f)) ≤
      Late.across t w y v + Late.distance y + excess y.near v := by
  intro r f
  have g : y.near = top r f - excess y.near v := (arm_eq y v).2
  have h : v = face r f + excess y.near v := (arm_eq y v).1
  rw [Late.across]
  have d := Late.distance_nn m.legal
  have x := excess0 y.near v
  rcases max_choice 0 (slack t w-face r f) with u|u
  · rw [u]; exact (min_le_right ..).trans (add_nonneg (add_nonneg (le_max_left ..) d) x)
  have q : min (top r f) (slack t w-face r f) =
      min y.near (slack t w-v)+excess y.near v := by
    rw [←min_add_add_right];congr 1 <;> linarith
  rw [u,q]
  exact add_le_add (by linarith [le_max_right 0 (min y.near (slack t w-v)-Late.distance y)]) le_rfl

theorem across_cost (m : A.Region y) (vn : 0 ≤ v) (a : Job) (t : BTree V) (w : ℝ) :
    let r := Late.near y v
    let f := slack y v
    cx a * min (top r f) (max 0 (slack t w-face r f)) ≤
      cx a * Late.across t w y v + D*Late.distance y + excess y.near v/10 := by
  have e0 : D ≤ 1/10 := by norm_num [D,δ,e,δ₃,s]
  have u := bounds_cx a
  have h := mul_le_mul_of_nonneg_left (across_limit m vn t w) u.1
  have d := mul_le_mul_of_nonneg_right u.2 (Late.distance_nn m.legal)
  have x := mul_le_mul_of_nonneg_right (u.2.trans e0) (excess0 y.near v)
  intro r f
  unfold r f
  linarith only [h,d,x]

def reserveSide (A : World V ι) (c : Site V) :=
  sideMoney A c + c.fourExtra A*c.len4

namespace Setting
variable (s : Setting A c a b)
include s

theorem chest_i (i : Late.cherry c.i) (j : ¬Late.cherry c.j) :
    reserveSide A c + cx a*Late.across c.i c.a c.j c.b + a.chargeC b ≤ chest A a c := by
  have l := Late.cherry_height i s.twins.head.part.left.legal s.twins.head.part.legal.2.1
  have g : 0 ≤ c.lenR := le_max_left ..
  have y : a.singleExtra b = c.lenL := by
    simp [Job.singleExtra,Signal.paired,s.c_i,s.c_j,i,j,s.u,s.z,s.v,Site.lenL,Site.levelL,l]
  rw [Job.chargeC,y]
  rcases s.config.legal.parent with v|v <;>
    simp [s.c_i,s.c_j,i,j,Signal.paired,afterhours,chest,cx,v,doubles,daylight,
      nearby,uniform,Funds.add,reserveSide]
  linarith

theorem chest_j (j : Late.cherry c.j) (i : ¬Late.cherry c.i) :
    reserveSide A c + cx a*Late.across c.j c.b c.i c.a + a.chargeC b ≤ chest A a c := by
  have l := Late.cherry_height j s.twins.head.part.right.legal s.twins.head.part.legal.2.2.2
  have g : 0 ≤ c.lenL := le_max_left ..
  have y : a.singleExtra b = c.lenR := by
    simp [Job.singleExtra,Signal.paired,s.c_i,s.c_j,i,j,s.u,s.z,s.v,Site.lenR,Site.levelR,l]
  rw [Job.chargeC,y]
  rcases s.config.legal.parent with v|v <;>
    simp [s.c_i,s.c_j,i,j,Signal.paired,afterhours,chest,cx,v,doubles,daylight,
      nearby,uniform,Funds.add,reserveSide]
  linarith

theorem nonsplit (i : Late.cherry c.i ∨ Late.cherry c.j) : ¬a.split := by
  intro sp
  obtain ⟨_,_,p,q⟩ := s.config.split sp
  rcases i with l|r
  · rw [s.i.mpr l] at p;cases p
  · rw [s.j.mpr r] at q;cases q

theorem step_l (i : Late.cherry c.i) (j : ¬Late.cherry c.j) :
    onOther a b ≤ cx a * Late.across c.i c.a c.j c.b + D*Late.distance c.j + rightExtra c := by
  have d : a.adjacent := by simp [Role.adjacent,s.c_i,s.c_j,i,j]
  rw [onOther,ite_eq_left d,Job.moveC,ite_eq_left (s.c_i.trans i),s.H,s.u,s.W]
  exact across_cost s.twins.head.part.right s.twins.head.part.legal.2.2.2 _ _ _

theorem step_r (j : Late.cherry c.j) (i : ¬Late.cherry c.i) :
    onOther a b ≤ cx a * Late.across c.j c.b c.i c.a + D*Late.distance c.i + leftExtra c := by
  have d : a.adjacent := by simp [Role.adjacent,s.c_i,s.c_j,i,j]
  rw [onOther,ite_eq_left d,Job.moveC,s.c_i,ite_eq_right i,s.G,s.v,s.w]
  exact across_cost s.twins.head.part.left s.twins.head.part.legal.2.1 _ _ _
end Setting
end
end DD.Weave
