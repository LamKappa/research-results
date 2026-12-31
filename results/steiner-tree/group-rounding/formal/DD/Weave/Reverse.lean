import DD.Weave.Entry
import DD.Weave.Unary

namespace DD.Weave
open KSum Twig Price Early Budget Tile Tile.Kind
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {z : V} {c : Site V}
    {t : BTree V} {w : ℝ}

theorem flipped (b a : Geo) (hk : a.k = b.k)
    (u : a.u = b.v) (v : a.v = b.u) (p : a.z = b.z) :
    a.bare = b.bare + Price.L*(a.g-b.g) := by
  unfold Geo.bare Geo.energy Geo.uStar
  rw [hk,u,v,p];ring

namespace Wire
variable (r : Wire A c z t w)
include r

theorem expose (p : ℝ) (n : Note) :
    let a := unaryCase A p c t w n
    let b := ray c t w n
    Entry a b c ∧ (c.nominal 0).bare = b.bare + Price.L*(mate c-c.left) := by
  intro a b
  have ub : b.u = 0 := rfl
  have bv : b.v = slack t w := rfl
  have k := ((r.geom n).single rfl).1
  change b.k = min c.left (slack t w) at k
  have kc := Site.OK.k_eq (c:=c) 0
  have g : (c.nominal 0).g-b.g = mate c-c.left := by
    change (c.right-c.left)-(Late.near t w-c.left) = _
    linarith [r.real_sum]
  have h := r.head
  rcases r.lone with ⟨l,e,d⟩|⟨l,e,d⟩
  · have zw : c.u = 0 := by
      simp [Site.u,l,slack,remain,BTree.near,neg_nonpos.mpr h.part.legal.2.1]
    have b0 : b = c.nominal (shortAngle c n) := by
      dsimp [b,ray,Site.nominal,Site.right,Site.v']
      rw [zw,e,d];rfl
    have ii : a.i = tag A p c.i := by rw [l];rfl
    have jj : a.j = tag A p c.j := by rw [e];rfl
    rw [b0] at g ⊢
    have meq : mate c-c.left = 0 := by rw [←g];exact sub_self _
    rw [meq,mul_zero,add_zero]
    exact ⟨card A c p ii jj _,rfl⟩
  · have zw : c.v' = 0 := by
      simp [Site.v',l,slack,remain,BTree.near,neg_nonpos.mpr h.part.legal.2.2.2]
    have xx : c.u = slack t w := by rw [Site.u,e,d]
    rw [←xx,min_eq_right h.ux] at k
    have ke : c.k = c.u := by
      have m : c.k ≤ c.u+c.v' := (min_le_right ..).trans (min_le_left ..)
      rw [zw,add_zero] at m
      exact le_antisymm m h.k_i
    have xc := k.trans ke.symm
    have eq : b.v = c.u := bv.trans xx.symm
    refine ⟨⟨rfl,by rw [Geo.uStar,xc];rfl,?_,?_⟩,?_⟩
    · rw [Geo.vStar,Site.V',ub,xc,eq,zw,max_comm (0:ℝ) c.u];rfl
    · intro f
      have i : (a.i == C) = false := rfl
      have j : a.j = tag A p c.i := by rw [e];rfl
      have a0 : ¬Late.cherry c.j := by rw [l];exact Bool.false_ne_true
      simp only [patches,i,j,uses_cherry,Site.patch,Site.patchL,Site.patchR,Site.upperL,
        Site.lowL,Site.lowR,a0,zw,eq,ub,Bool.false_eq_true,ite_false,zero_add,add_zero]
      change (if Late.cherry c.i then max 0 (min f (max 0 (min c.left c.u - c.z)) -
        max 0 (0-c.z)) else 0) = _
      rw [min_eq_right h.ux]
    · rw [←g]
      exact flipped _ _ (kc.symm.trans xc.symm) eq.symm (zw.trans ub.symm) rfl

theorem cover_cap (L : ℝ) : Late.cap c.tree c.w L =
    min c.left (max 0 (Late.near t w-c.w-L)) := by
  have q : min (Late.near c.i c.a) (Late.near c.j c.b) = c.left :=
    min_eq_left r.head.xy
  have u := (Late.inner_iff _).mpr r.inner
  rw [Site.tree,Late.cap]
  rw [q]
  rcases r.lone with ⟨l,e,d⟩|⟨l,e,d⟩ <;> rw [l,e,d] <;> simp [Late.potential,show Late.inner (.tip z) = false from rfl,u]

theorem active_pay : table A c = single A c z t w := by
  have inn := r.inner
  rcases r.lone with ⟨l,e,d⟩|⟨l,e,d⟩ <;> rw [table,l,e,d] <;> cases t <;>
    first | exact False.elim inn | rfl
end Wire
end
end DD.Weave
