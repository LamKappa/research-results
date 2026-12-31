import DD.Weave.Relay
import DD.Weave.Clip
namespace DD.Weave.Wire
open KSum Finset Price Twig Late Early Budget
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι}
variable {t : BTree V} {w B Q R M H : ℝ} {c y : Site V} {z u : V}
variable (h : Wire A c z t w)
include h

theorem third {f : ℝ → ℝ} (cost : Budget.Bound f H M)
    (b : B ≤ delay c t w) (q : B ≤ Q) (r : R ≤ B)
    (pay : ∀ l, 0 < l → l ≤ R →
      e₃ ≤ Late.more A 1 2 (Late.sites t (l+slide t w c.left)) + f l) :
    e*max 0 B + e₃*max 0 R ≤
      part A c.tree 3 Q + debt A c z t w + width f := by
  let g l := Simple.strip (extra A c.tree 3) Q l +
        borrow A 0 (Late.next t) z t (slide t w c.left) l
  have Vg : Budget.Bound g _ _ :=
    ((safe_three h.head.part).cut Q).add (toll_bound A (Late.next t) 0 z t _ h.home)
  have t1 := ((Budget.Bound.bar B).scale e_pos.le).add ((Budget.Bound.bar R).scale e₃_pos.le)
  have fee : width (fun l => e*upto B l+e₃*upto R l) ≤ width (fun l => g l+f l) := by
    apply t1.compare (Vg.add cost)
    intro l pl
    by_cases c1 : l ≤ B
    · unfold g
      rw [upto,ite_eq_left c1,mul_one,Simple.strip,ite_eq_left (c1.trans q),upto]
      have d := c1.trans b
      split
      · rename_i lR
        rw [mul_one]
        linarith only [h.extends2 d,pay l pl lR]
      · rw [mul_zero,add_zero]
        have hk := h.extends2 d
        have nn := more_nn (by decide : 1≤2) 1 (spots h.child (l+slide t w c.left))
        linarith only [hk,nn,cost.nonneg pl]
    · rw [upto,upto,ite_eq_right c1,ite_eq_right (fun e => c1 (e.trans r)),mul_zero,mul_zero,add_zero]
      exact add_nonneg (Vg.nonneg pl) (cost.nonneg pl)
  unfold g at fee
  simp only [Lin.add,Lin.mul,Budget.length] at fee
  exact fee

omit h in
theorem two_team (m : A.Region t) (ch : Late.cherry t) :
    e₃ ≤ Late.more A 1 2 (labels t) + interference A 3 t.rep {trigger t} := by
  obtain ⟨v,i,j,a,b,rfl⟩ := cherry_eq ch
  have x : i ∈ A.U := m.left.rep
  have y : j ∈ A.U := m.right.rep
  have g := more_step (n:=1) (k:=3) (j:=2) (by decide) (by decide)
    x (Subset.refl ({i,j} : Finset V)) (singleton_nonempty j) 1
  rw [show (1+1:ℕ)=2 from rfl,pv_p2] at g
  rw [rep_first m.sorted,labels_fork,labels_tip,labels_tip,singleton_union,
    trigger,BTree.rep,BTree.rep,paid_back,ite_eq_left rfl]
  linarith only [g,more_nn (by decide : 1≤1) 2 (singleton_subset_iff.mpr y),
    toll_pos x 0 3 {j}]

theorem into_pair (ch : Late.cherry t) (b : B ≤ delay c t w) (q : B ≤ Q) :
    (e+e₃) * max 0 B ≤ part A c.tree 3 Q + debt A c z t w + carryFee A t := by
  let fee := Late.interference A 3 t.rep {trigger t}
  have k := ((Budget.Bound.bar t.near).scale (show 0 ≤ fee from (full_cherry h.child ch).1))
  rw [add_mul,carryFee,show fee*t.near = width (fun x => fee*upto t.near x) by
    rw [Lin.mul,paid_upto (t.near_nonneg h.child.legal)]]
  refine h.third k b q le_rfl ?_
  intro l _ hl
  have at1 := hl.trans (b.trans h.cap_space)
  have at2 := visit (hl.trans b)
  rw [upto,ite_eq_left at1,mul_one]
  have eq : Late.sites t (l+slide t w c.left) = labels t := by
    rw [flat_cherry ch]
    split; rfl
    rename_i no
    rw [flat_cherry ch,ite_eq_right no] at at2
    exact (not_nonempty_empty at2).elim
  rw [eq];exact two_team h.child ch
end
end DD.Weave.Wire
