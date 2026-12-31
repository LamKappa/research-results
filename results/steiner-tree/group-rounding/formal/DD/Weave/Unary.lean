import DD.Weave.Path
import DD.Weave.Note
/-! Normalize the direct arm without changing its physical endpoints.
A direct leaf on the farther side contributes a separate length difference. -/
namespace DD.Weave
open Tile Tile.Kind KSum Finset Early Price Twig Budget
noncomputable section

variable {V ι : Type} [DecidableEq V]
def mate (c : Site V) := if immediate c.tree then c.left else c.right
def innerGap (c : Site V) (t : BTree V) (w : ℝ) := Late.near t w-c.left

def shortAngle (c : Site V) (n : Note) := n.angle*(c.left+c.z)
def ray (c : Site V) (t : BTree V) (w : ℝ) (n : Note) : Geo :=
  ⟨c.left,Late.near t w,c.z,0,slack t w,shortAngle c n⟩

def unaryCase (A : World V ι) (p : ℝ) (c : Site V) (t : BTree V) (w : ℝ) (n : Note) : Job :=
  let i := tag A p c.tree
  let j := tag A p t
  let d := if j==Z then pick (innerGap c t w) (Late.near t w)
           else if j==N && i==N then segment c t w else 0
  ⟨⟨T,j,i,n.state⟩,d,false,0,0⟩

variable {A : World V ι} {c y : Site V} {p L w : ℝ} {z : V} {t : BTree V} {n : Note}

namespace Wire
variable (r : Wire A c z t w)
include r

theorem data : info c.tree = some ⟨z,t,w⟩ := by
  have inn := r.inner
  rcases r.lone with ⟨u,k,h⟩|⟨u,k,h⟩
  · rw [Site.tree,u,k,h]
    cases t with
    | tip => exact False.elim inn
    | fork => rfl
  · rw [Site.tree,u,k,h]
    cases t with
    | tip => exact False.elim inn
    | fork => rfl

theorem nonpair : ¬Late.cherry c.tree := by
  have h := r.inner
  rcases r.lone with ⟨u,k,e⟩|⟨u,k,e⟩ <;> rw [Site.tree,u,k] <;>
    cases t <;> first | exact False.elim h | exact Bool.false_ne_true

theorem shape : c.left ≤ mate c ∧ c.right = max (mate c) (Late.near t w) ∧
    (Late.near t w = c.left ∨ mate c = c.left) ∧
    (¬immediate c.tree → Late.near t w = c.left) := by
  have h := r.head.xy
  have inn := r.inner
  rcases r.lone with ⟨u,k,f⟩|⟨u,k,f⟩
  · have eq : immediate c.tree := by
      rw [Site.tree,u,k];cases t with
      | tip => exact False.elim inn
      | fork => rfl
    have q : c.right = Late.near t w := by rw [Site.right,k,f];rfl
    rw [mate,ite_eq_left eq,←q,max_eq_right h]
    exact ⟨le_rfl,rfl,Or.inr rfl,fun m => (m eq).elim⟩
  · have eq : ¬immediate c.tree := by
      rw [Site.tree,u,k];cases t with
      | tip => exact False.elim inn
      | fork => exact Bool.false_ne_true
    have q : c.left = Late.near t w := by rw [Site.left,k,f];rfl
    rw [mate,ite_eq_right eq,←q,max_eq_left h]
    exact ⟨h,rfl,Or.inl rfl,fun _ => rfl⟩

theorem real_sum : mate c + Late.near t w = c.left + c.right := by
  obtain ⟨l,e,d,_⟩ := r.shape
  have u : c.left ≤ Late.near t w := r.close
  rcases d with g|g
  · rw [g,max_eq_left (by linarith)] at e
    linarith
  · rw [g,max_eq_right u] at e
    linarith

theorem ratio : 3*Late.near t w ≤ 10*c.left := by
  have inn := r.inner
  rcases r.lone with ⟨u,k,d⟩|⟨u,k,d⟩
  · have h : Reduce.Local A.J A.G A.x c.i c.a c.j c.b := r.head.part.normal.2.2
    rw [u,k,d] at h
    rw [Site.left,u,BTree.near,add_zero]
    cases t with
    | tip => exact False.elim inn
    | fork => exact h
  · have x : Late.near t w = c.left := by rw [Site.left,k,d];rfl
    rw [x];linarith [r.head.x0]

theorem nonnegative : 0 ≤ innerGap c t w := sub_nonneg.mpr r.close

theorem geom (n : Note) : (ray c t w n).Legal :=
  ⟨r.head.z0,min_le_right ..,r.close,le_rfl,r.head.x0,le_max_left ..,
    (Late.slack_bound r.child.legal r.length).trans (le_add_of_nonneg_left r.length)⟩

theorem highChild (h : tag A p c.tree = N) : tag A p t ≠ Z := by
  have pos : p ≤ A.slice c.tree := by
    by_contra! pp
    rw [major_tag _ _ (show Inner c.tree from trivial) r.nonpair,ite_eq_right pp.not_ge] at h
    contradiction
  exact child_below r.child r.lone.sub pos

theorem split_rate (n : Note) :
    let a := unaryCase A p c t w n
    a.way < a.unaries := by
  have e := below c.z (slack t w) r.head.z0 (le_max_left ..)
  have g : 10*innerGap c t w ≤ 7*Late.near t w := by unfold innerGap;linarith [r.ratio]
  have f := (Weave.within r.nonnegative g).1
  by_cases tZ : tag A p t = Z
  · simpa [unaryCase,Role.unaries,tZ] using f
  by_cases tN : tag A p t = N
  · by_cases pN : tag A p c.tree = N
    · simpa [unaryCase,Role.unaries,tN,pN,segment] using e.1
    · simp [unaryCase,Role.unaries,tN,pN]
  · simp [unaryCase,Role.unaries,tZ,tN]

theorem legal (prop : Legal A p c.tree c.w L n) :
    Tile.Layout (unaryCase A p c t w n) := by
  have isT : (unaryCase A p c t w n).unary := rfl
  have q : tag A p c.tree = N ∨ tag A p c.tree = Z := by
    rw [major_tag _ _ (show Inner c.tree from trivial) r.nonpair]
    split <;> simp
  refine ⟨tag_inner _ _ r.inner,q,fun z => ⟨by exact fun h => Kind.noConfusion (show T = Z from h),r.highChild z⟩,prop.within.1,
    fun _ => isT,fun _ => ⟨r.split_rate n,rfl,rfl,rfl⟩,fun z => (z isT).elim,
    fun z => (z isT).elim,fun z => (z isT).elim⟩

end Wire
end
end DD.Weave
