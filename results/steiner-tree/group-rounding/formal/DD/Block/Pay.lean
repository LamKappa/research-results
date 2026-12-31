import DD.Block.Grow
import DD.Block.Ten

namespace DD.Block
open KSum Early Price Twig Weave Budget
noncomputable section

variable {V ι : Type} [DecidableEq V] (A : World V ι)
def Funded (R p : ℝ) (X : Branch V) (L : ℝ) (n : Note) :=
  ∃ k d c, Chain A R d k X c ∧ k ≤ 9 ∧ (n = zero → k = 0) ∧
    c ≤ gap A p X L n + A.first d + pending X k

variable {A} {R p L : ℝ} {n : Note} {X Y : Branch V} {c : Site V}
    {d : Finset V → ℝ} {i j : Note}

omit [DecidableEq V] in
theorem pending0 (X : Branch V) (h : 0 ≤ X.length) : 0 ≤ pending X 0 := by
  rw [pending];split
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (by norm_num) penny_pos.le) h

theorem clear_balance (v : 0 ≤ X.length)
    (k : X.Gain R d) (m : 0 ≤ gap A p X L n + A.first d) : Funded A R p X L n :=
  ⟨0,d,0,.done k,by decide,fun _ => rfl,add_nonneg m (pending0 _ v)⟩

namespace Funded

theorem delayed (h : Funded A R p X L n) (u : 0 ≤ X.length) :
    ∃ f, X.Gain R f ∧ 0 ≤ gap A p X L n + A.first f + 30*penny*X.length := by
  obtain ⟨_,f,_,w,b,_,r⟩ := h
  exact ⟨f,w.output.1,w.output.2.trans (r.trans (add_le_add le_rfl (amount b u)))⟩

theorem more {P : ℝ} {y : Note} (m : Rung A X Y) (mark : n ≠ zero)
    (earns : gap A p Y P y + reward A X Y - penny*X.length ≤ gap A p X L n)
    (tail : Funded A R p Y P y) : Funded A R p X L n := by
  obtain ⟨k,f,c,t,nine,_,h⟩ := tail
  have v := band_zero m.below m.child
  have fee := (debt_limit Y k v)
  have advance := residual nine m.long m.scale
  have buffer : reward A X Y + c ≤ gap A p X L n + A.first f + cushion (k+1) X.length :=
    by linarith only [earns,h,fee,advance]
  rcases lt_or_eq_of_le nine with bound|rfl
  · refine ⟨k+1,f,_,.more m t,by omega,fun w => (mark w).elim,?_⟩
    rw [pending,ite_eq_right (by simp)]
    exact buffer
  · obtain ⟨d',u,q⟩ := ten (Chain.more m t)
    have e := paid10 m.w0 (m.top (by exact ⟨by linarith [m.w0],by linarith [m.w0]⟩))
    refine clear_balance m.long u ?_
    rw [show 9+1=10 by rfl] at buffer
    linarith only [buffer,q,e]

theorem pair (m : c.OK A)
    (left : Funded A R p (leftHand c) c.right i)
    (right : Funded A R p (rightHand c) c.left j)
    (claim : 30*penny*c.left + 30*penny*c.right + penny*c.w ≤ unroll A p c L n i j) :
    Funded A R p (outer c) L n := by
  obtain ⟨l,k,u⟩ := left.delayed m.x0
  obtain ⟨r,t,v⟩ := right.delayed m.y0
  have c0 : 0 ≤ (outer c).length := band_zero m.part m.w0
  have e : (outer c).Gain R (fun S => l S+r S) := fun S =>
     Branch.solid_join (a:=leftHand c) (b:=rightHand c) (v:=c.v) (w:=c.w) m.part.sorted m.part.left.legal m.w0 m.part.legal.2.1 (k S) (t S)
  refine clear_balance c0 e ?_
  rw [transition _ _ _ _ _ i j,Lin.add]
  rw [(scales m).1] at u
  rw [(scales m).2.1] at v
  linarith only [claim,u,v]

end Funded

theorem tip (A : World V ι) (R p : ℝ) (v : V) (w L : ℝ) (n : Note)
    (m : 0 ≤ w) : Funded A R p ⟨.tip v,w⟩ L n := by
  let X : Branch V := ⟨.tip v,w⟩
  have g : X.Gain R 0 := X.raw trivial trivial m R
  refine ⟨0,0,0,.done g,by decide,fun _ => rfl,?_⟩
  rw [leaf_gap _ _ _ _ _ _ m,map_zero]
  simp [pending,Late.inner,cushion,Branch.length,Branch.x,BTree.near,penny]
  linarith

theorem end_pair (m : c.OK A) (d : InBand p) (ok : Legal A p c.tree c.w L n)
    {x y : V} (i : c.i = .tip x) (j : c.j = .tip y) (R : ℝ) :
    Funded A R p (outer c) L n := by
  have g := (outer c).raw m.part.sorted m.part.legal m.w0 R
  have w := stem_pair m d i j ok
  have l : c.left = c.a := by simp [Site.left,i,BTree.near]
  have r : c.right = c.b := by simp [Site.right,j,BTree.near]
  have a : gap A p (leftHand c) c.right zero = -penny*c.left := by
    rw [leftHand,i,l,leaf_gap _ _ _ _ _ _ m.part.legal.2.1]
  have b : gap A p (rightHand c) c.left zero = -penny*c.right := by
    rw [rightHand,j,r,leaf_gap _ _ _ _ _ _ m.part.legal.2.2.2]
  have ch : Late.cherry (outer c).t := by
    change Late.cherry c.tree;rw [Site.tree,i,j];rfl
  refine ⟨0,0,0,.done g,by decide,fun _ => rfl,?_⟩
  rw [transition _ _ _ _ _ zero zero,map_zero,a,b,pending,ite_eq_right
      (show ¬(0 = (0:ℕ) ∧ Late.inner (outer c).t ∧ ¬Late.cherry (outer c).t)
        from fun h => h.2.2 ch),(scales m).2.2,cushion]
  rw [Site.g] at w
  norm_num [penny]
  linarith only [w,over0 c.left c.w,m.xy,m.w0]

end
end DD.Block
