import DD.Weave.Base
import DD.Weave.Length

namespace DD.Weave
open KSum Price Twig Early Budget Tile Tile.Kind
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {ξ L : ℝ}
    {c : Site V} {n : Note}

omit [DecidableEq V] in
theorem cap_pair {t : BTree V} (e : Late.cherry t) (w L : ℝ) :
    Late.cap t w L = 0 := by
  obtain ⟨v,i,j,a,b,rfl⟩ := Late.cherry_eq e
  simp [Late.cap,Late.potential,Late.inner]

theorem head_tip {t : BTree V} (x : ¬Late.inner t) (n : Note)
    (A : World V ι) (ξ w L) :
    transfer A ξ t w L n = m*w := by rw [transfer,ite_eq_right x]

theorem value_pair {t : BTree V} (e : Late.cherry t) (A : World V ι) (w ξ L : ℝ) :
    transfer A ξ t w L zero =
      m*(Late.near t w + slack t w) + Price.cherry*(Late.near t w - slack t w)
      + excess t.near w/10 + carryFee A t := by
  rw [transfer,ite_eq_left ((Late.inner_iff _).mpr (Late.cherry_inner e)),is_cherry e,
    passage,pair_ret e]
  simp [bulkLoss,sendMore,held,pulse,entered,Tile.Kind.plain,facePrice,
      token,zero,Tile.Role.need,Tile.Role.relay,Tile.Role.rate,Tile.Role.mid,Tile.Role.wide,
      Tile.Role.hi,Tile.Role.lo,Tile.Role.banded,Tile.Role.delay,Tile.Role.spare,Tile.Role.shut,
      Tile.Role.half,Tile.Role.factor,Tile.Role.odd,Tile.Role.fullCost,Tile.Role.third,Tile.Kind.last]

theorem stem_pair (h : c.OK A) (p : InBand ξ) {x y : V} (u : c.i = .tip x)
    (v : c.j = .tip y) (q : Legal A ξ c.tree c.w L n) :
    c.g/20 + (9/10000)*over c.left c.w ≤ unroll A ξ c L n zero zero := by
  have cc : Late.cherry c.tree := by rw [Site.tree,u,v];rfl
  have ch := is_cherry cc A ξ
  have nt := q.terminal (Or.inl ch)
  have T := Late.cherry_inner cc
  have z : c.u = 0 := by simp [Site.u,u,slack,BTree.near,remain,neg_nonpos.mpr h.part.legal.2.1]
  have b : c.v' = 0 := by simp [Site.v',v,slack,BTree.near,remain,neg_nonpos.mpr h.part.legal.2.2.2]
  have i0 : mass A c.i ξ = s := by rw [u];rfl
  have j0 : mass A c.j ξ = s := by rw [v];rfl
  have ix : c.left = c.a := by simp [Site.left,u,BTree.near]
  have jx : c.right = c.b := by simp [Site.right,v,BTree.near]
  have m0 := phase_lower h.part ξ
  have m1 : retainedRate A ξ c.tree = δ := by rw [true_light h.part T p,ch];rfl
  have drift_eq : drift A ξ c = mass A c.tree ξ*c.g - δ*c.z := by
    rw [drift,i0,j0,z,b,m1];ring
  have bare : (c.nominal 0).bare = (23/18-Price.B+tau)*c.z+Price.L*c.g := by
    have k0 : (c.nominal 0).k = 0 := by
      have e := (h.gen 0).k0
      have t := Tile.Geo.Legal.kuv (c.nominal 0)
      change _ ≤ c.u+c.v' at t;rw [z,b,add_zero] at t
      exact le_antisymm t e
    rw [Tile.Geo.bare,Tile.Geo.energy,Tile.Geo.uStar,k0]
    change _ + Price.L*c.g + _ + _ - _ = _
    simp only [Site.nominal,z,b,max_self,min_self,sub_zero,zero_sub,max_eq_left
      (neg_nonpos.mpr h.z0),max_eq_right h.z0]
    unfold Site.g;ring
  have root : Weave.table A c = uniform (carryFee A c.tree) := by
    rw [Weave.table,u,v]
  have sel : phase A c.tree ξ (Weave.table A c).high (Weave.table A c).low = carryFee A c.tree := by
    simp [root,phase,uniform]
  rw [in_hand h ξ L 0,nt,cap_pair cc,bare,drift_eq,sel,value_pair cc,
    head_tip (show ¬Late.inner c.i by rw [u];exact Bool.false_ne_true),
    head_tip (show ¬Late.inner c.j by rw [v];exact Bool.false_ne_true)]
  have cost := unit_gain h p
  have small : c.g/20 ≤ (Price.L+m+mass A c.tree ξ)*c.g := by
    rw [div_eq_inv_mul];apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr h.xy)
    norm_num [m,Price.L,Price.h,s];linarith
  have cmp : (m+Price.cherry+1/20+9/10000)*over c.left c.w ≤ spine A ξ c := by
    apply le_trans _ cost
    apply mul_le_mul_of_nonneg_right _ (over0 ..)
    norm_num [m,Price.cherry,Price.B,Price.L,tau,δ,e₃,e,δ₃,Price.turn',s,Price.h]
  rw [Late.near,h.r_eq,(extra_slice h).2,h.sort,Site.rho]
  rw [←ix,←jx]
  unfold Site.g at small ⊢
  have len : c.w = c.z+over c.left c.w := by linarith [(extra_slice h).1]
  have w1 := congrArg (fun x => m*x) len
  have w2 := congrArg (fun x => Price.cherry*x) len
  unfold Price.cherry at w2 cmp ⊢
  linarith only [small,cmp,w1,w2]
end
end DD.Weave
