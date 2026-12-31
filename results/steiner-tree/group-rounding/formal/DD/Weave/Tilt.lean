import DD.Weave.Corrections
import DD.Weave.Start
import DD.Weave.Next
import DD.Weave.Choose
/-! Casting the angular adjustments into the local inequalities. -/
namespace DD.Weave
open Price Early KSum Twig Budget Tile Tile.Kind Finset
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι} {c : Site V}
    {t : BTree V} {z : V} {w L p : ℝ} {n : Note}

namespace Wire
variable (r : Wire A c z t w)
include r

theorem tilt (p0 : InBand p) :
    let f := retainedRate A p t
    let g := retainedRate A p c.tree
    (f+g-s)*innerGap c t w + (s-Imax)*(mate c-c.left) +
      f*slack t w - g*c.z ≤ drift A p c := by
  intro f g
  have pl := sub_nonneg.mpr r.head.xy
  have nn := phase_lower r.head.part p
  have u := from_below A t p
  have y := from_below A c.tree p
  have cap := high_le r.child r.inner p0
  have inn := r.inner
  unfold drift
  rcases r.lone with ⟨l,h,e⟩|⟨l,h,e⟩
  · have u0 : c.u = 0 := by
      simp [Site.u,l,slack,BTree.near,remain,neg_nonpos.mpr r.head.part.legal.2.1]
    have ne : immediate c.tree := by
      rw [Site.tree,l,h];cases t <;> first | exact False.elim inn | rfl
    have eq : innerGap c t w = c.g := by rw [innerGap,Site.g,Site.right,h,e];rfl
    have v0 : c.v' = slack t w := by rw [Site.v',h,e]
    rw [eq,mate,ite_eq_left ne,sub_self,mul_zero,add_zero,u0,mul_zero,add_zero,v0,h,l]
    have b : mass A (.tip z) p = s := rfl
    rw [b]
    exact sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (add_le_add u y) _) pl) le_rfl) _
  · have v0 : c.v' = 0 := by
      simp [Site.v',l,slack,BTree.near,remain,neg_nonpos.mpr r.head.part.legal.2.2.2]
    have ne : ¬immediate c.tree := by
      rw [Site.tree,l,h];cases t <;> first | exact False.elim inn | exact Bool.false_ne_true
    have g0 : innerGap c t w = 0 := sub_eq_zero.mpr (r.shape.2.2.2 ne)
    have u0 : c.u = slack t w := by rw [Site.u,h,e]
    rw [mate,ite_eq_right ne,g0,mul_zero,zero_add,u0,v0,mul_zero,add_zero,h,l]
    have b : mass A (.tip z) p = s := rfl
    rw [b]
    exact sub_le_sub_right (add_le_add (mul_le_mul_of_nonneg_right
      (by linarith only [cap,nn]) pl) le_rfl) _

theorem tilted (p0 : InBand p) (n : Note) :
    let a := unaryCase A p c t w n
    let b := ray c t w n
    diffOne b (discount A p c.tree) (discount A p t) + (s-Imax)*(mate c-c.left) ≤
      drift A p c - fixed a b + cutFee A p c n -
        discount A p t*(slack t w/2+3*innerGap c t w/4) := by
  intro a b
  have k := r.tilt p0
  rw [loan_cast r.child p0 r.inner,loan_cast r.head.part p0 (show Inner c.tree from trivial)] at k
  have i : a.i = T := rfl
  have j : a.j = tag A p t := rfl
  have u : a.ty = tag A p c.tree := rfl
  rw [diffOne,fixed,i,j,u,cutFee]
  push_cast
  rw [tip_up]
  simp only [b,ray,Geo.g,Geo.r,Site.rho,innerGap] at k ⊢
  linarith only [k]
end Wire

namespace Twins
variable (r : Twins A c)
include r

theorem tilted (p0 : InBand p) (n : Note) :
    let a := splitJob A p c n
    let b := projected c n
    diffTwo a b (discount A p c.tree) (discount A p c.i) (discount A p c.j) ≤
      drift A p c - fixed a b + cutFee A p c n -
        discount A p c.i*(c.u/2) - discount A p c.j*(c.v'/2) := by
  intro a b
  have i := cover_near r.head.part.left p0 r.i
  have j := top_rate r.head.part.right p0 r.j
  have s := top_rate r.head.part p0 (show Inner c.tree from trivial)
  have k := mul_le_mul_of_nonneg_right (sub_le_sub (add_le_add j s) i)
    (show 0 ≤ c.g from sub_nonneg.mpr r.head.xy)
  have i1 : a.i = tag A p c.i := rfl
  have j1 : a.j = tag A p c.j := rfl
  have q : a.ty = tag A p c.tree := rfl
  have x : b.g = c.g := rfl
  have y : b.u = c.u := rfl
  have z : b.v = c.v' := rfl
  have v : b.z = c.z := rfl
  have d : b.r = c.rho := rfl
  have w : b.q = shortAngle c n := rfl
  rw [diffTwo,fixed,cutFee,drift,i1,j1,q,x,y,z,v,d,w,loan_cast r.head.part.left p0 r.i,
    loan_cast r.head.part.right p0 r.j,loan_cast r.head.part p0 (show Inner c.tree from trivial)]
  push_cast
  linarith only [k]

theorem twins_low (p0 : InBand p) (u : Legal A p c.tree c.w L n) :
    let a := splitJob A p c n
    let b := projected c n
    (if a.ty == Z then (if a.i == Z then δ₃*min b.g (b.u/2) else 0) -
      δ₃*max 0 (a.lowCharge b) else 0) ≤ drift A p c - fixed a b + cutFee A p c n -
        discount A p c.i*(c.u/2) - discount A p c.j*(c.v'/2) := by
  intro a b
  apply le_trans _ (r.tilted p0 n)
  have i : labels c.i ⊆ labels c.tree := by rw [Site.tree,labels_fork];exact subset_union_left
  have j : labels c.j ⊆ labels c.tree := by rw [Site.tree,labels_fork];exact subset_union_right
  have g := bracket r.head.part p
  change _ ≤ diffTwo a b _ _ _
  split
  · exact take_two a (r.head.gen _) g.1 g.2
      (fun e => ⟨compare_low r.head.part.left i e,(bracket r.head.part.left p).2⟩)
      (fun e => ite_eq_right e) (fun e => compare_low r.head.part.right j e)
      (fun e => ite_eq_right e)
  · rename_i h
    have layout := r.legal u
    have e : a.ty = N := layout.parent.resolve_right (mt beq_iff_eq.mpr h)
    obtain ⟨l,o⟩ := layout.high e
    have x : tag A p c.tree ≠ Z := mt beq_iff_eq.mpr h
    have y : tag A p c.i ≠ Z := l
    have z : tag A p c.j ≠ Z := o
    have f : a.i ≠ Z := l
    simp [diffTwo,discount,x,y,z,f]
end Twins
end
end DD.Weave
