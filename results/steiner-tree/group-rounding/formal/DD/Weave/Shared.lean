import DD.Weave.Split
import DD.Weave.Relay
import DD.Weave.Note
import DD.Late.More
namespace DD.Weave
open KSum Twig Clock Late Finset Price Early Budget
noncomputable section
variable {V ι : Type} [DecidableEq V]
variable {A : World V ι} {c : Site V} {t : BTree V} {x d b l : ℝ} {k : ℕ}

theorem two_labels (m : A.Region t) (ch : Late.cherry t) :
    Twig.labels t = {t.rep,trigger t} := by
  obtain ⟨a,i,j,w,h,rfl⟩ := Late.cherry_eq ch
  rw [rep_first m.sorted]
  simp [BTree.rep,trigger]

theorem double_reach (m : A.Region t) (ch : Late.cherry t) {B : Finset V}
    (sub : labels t ⊆ B) (h : B ⊆ A.U) (r : 2 ≤ k) :
    e-A.hold t.rep (trigger t) ≤ more A 0 k B := by
  have z := m.sub (hits t)
  have key := cash_pair m.rep z r
  rw [←key,←two_labels m ch]
  exact more_mono (by omega) le_rfl sub h

def receives (c : Site V) (t : BTree V) (x : ℝ) :=
  ∀ l, 0 < l → l ≤ x → labels t ⊆ Late.sites c.tree l

theorem left_reach (h : c.OK A) (ch : Late.cherry c.i) :
    receives c c.i (c.left-c.a) := by
  intro l _ u
  rw [Late.sites,h.sort,Site.tree,Late.reach]
  refine Subset.trans ?_ subset_union_left
  have le : c.i.near - (c.left-l-Late.step c.i c.j c.a c.b) ≤ c.i.near := by
    linarith [Late.step_le c.i c.j h.part.legal.2.1 c.b]
  have e := Late.flat_cherry ch (c.i.near-(c.left-l-Late.step c.i c.j c.a c.b))
  rw [ite_eq_left le,Late.sites,sub_sub_cancel] at e
  exact fun _ h => e.symm ▸ h

theorem right_reach (h : c.OK A) (ch : Late.cherry c.j) :
    receives c c.j (c.left-c.b) := by
  intro l _ u
  rw [Late.sites,h.sort,Site.tree,Late.reach]
  refine Subset.trans ?_ subset_union_right
  have le : c.j.near - (c.left-l-Late.step c.j c.i c.b c.a) ≤ c.j.near := by
    linarith [Late.step_le c.j c.i h.part.legal.2.2.2 c.a]
  have e := Late.flat_cherry ch (c.j.near-(c.left-l-Late.step c.j c.i c.b c.a))
  rw [ite_eq_left le,Late.sites,sub_sub_cancel] at e
  exact fun _ h => e.symm ▸ h

theorem reach_credit (h : c.OK A) (m : A.Region t) (ch : Late.cherry t)
    (k2 : 2 ≤ k) (k4 : k ≤ 4) (can : receives c t x)
    (d0 : 0 ≤ d) (l0 : 0 ≤ l) (small : l ≤ max 0 x)
    (bonus : ∀ w, 0 < w → w ≤ l → e+d ≤ extra A c.tree k w)
    (mx : x ≤ t.near) (tn : t.near ≤ x + b) :
    e*t.near+d*l ≤ bulk A c.tree k + carryFee A t + e*b := by
  let e' := e - A.hold t.rep (trigger t)
  have z := m.sub (hits t)
  have pair := full_pair m.rep z
  have nn : 0 ≤ e' := by
    unfold e'
    rw [← cash_pair m.rep z (by decide : 2≤2)]
    exact more_nn (by decide : 1≤2) 0 (show ({t.rep,trigger t}:Finset V) ⊆ A.U by
      simp [insert_subset_iff,m.rep,z])
  have le : e' ≤ e := sub_le_self _ pair.1
  have cmp : width (fun w => e'*upto x w + d*upto l w) ≤ bulk A c.tree k := by
    have out := safe_extra h.part (by omega : 1≤k) k4
    refine (((Budget.Bound.bar x).scale nn).add
      ((Budget.Bound.bar l).scale d0)).compare out ?_
    intro w wn
    by_cases w1 : w ≤ l
    · have wx : w ≤ x := by rcases max_choice 0 x with q|q <;> linarith
      rw [upto,upto,ite_eq_left wx,ite_eq_left w1,mul_one,mul_one]
      exact (add_le_add le le_rfl).trans (bonus _ wn w1)
    · rw [upto,upto,ite_eq_right w1,mul_zero,add_zero]
      split
      · rename_i v
        rw [mul_one]
        exact double_reach m ch (can _ wn v) (spots h.part w) k2
      · rw [mul_zero];exact out.nonneg wn
  rw [Lin.add,Lin.mul,Lin.mul,Budget.length,paid_upto l0] at cmp
  have up := max_le (t.near_nonneg m.legal) mx
  have p := (mul_le_mul_of_nonneg_left up pair.1).trans
    (mul_le_mul_of_nonneg_right pair.2.1 (t.near_nonneg m.legal))
  dsimp only [e'] at cmp
  rw [carryFee]
  linarith only [cmp,p,mul_le_mul_of_nonneg_left tn e_pos.le,
    mul_le_mul_of_nonneg_left (le_max_right 0 x) e_pos.le]

theorem margin_reach (h : c.OK A) :
    0 ≤ span c ∧ span c ≤ max 0 (c.left-c.a) ∧ span c ≤ max 0 (c.left-c.b) :=
  ⟨le_min h.overlap_range.1 (le_max_left ..),
    (min_le_right ..).trans (max_le_max le_rfl (sub_le_sub_left (le_max_left ..) _)),
    (min_le_right ..).trans (max_le_max le_rfl (sub_le_sub_left (le_max_right ..) _))⟩

theorem duo_bonus (h : c.OK A) (a : Late.cherry c.i) (b : Late.cherry c.j)
    (l : ℝ) (pl : 0 < l) (sl : l ≤ span c) (d : 0 < extraLate A c) :
    e + extraLate A c ≤ extra A c.tree 4 l := by
  have stamp := margin_reach h
  have ax := sl.trans stamp.2.1
  have bx := sl.trans stamp.2.2
  have il := (le_max_iff.mp ax).resolve_left pl.not_ge
  have jr := (le_max_iff.mp bx).resolve_left pl.not_ge
  have lset := left_reach h a l pl il
  have rset := right_reach h b l pl jr
  have sub : ({c.first,c.second,trigger c.i,trigger c.j}:Finset V) ⊆ sites c.tree l := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨lset (World.rep_in _),rset (World.rep_in _),lset (hits _),rset (hits _)⟩
  have u := four_pay h.part.left.rep h.part.right.rep (h.part.left.sub (hits _))
    (h.part.right.sub (hits _)) sub
  have extra : 0 < e₃+e₄-correlations A c :=
    (lt_max_iff.mp d).resolve_left (lt_irrefl _)
  rw [extraLate,max_eq_right extra.le,←add_sub_assoc,←add_assoc]
  exact u
end
end DD.Weave
