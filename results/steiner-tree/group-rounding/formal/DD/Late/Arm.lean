import DD.Late.Reach
import DD.Late.Access
import DD.Late.Tangent
import DD.Early.Bands
/-! Real heights and endpoints of a two-leaf receiver. -/
namespace DD.Late
open Finset Twig Budget KSum Price
noncomputable section
variable {V ι : Type} {t i j : BTree V} {v : V} {a b w : ℝ}

theorem inner_iff (i : BTree V) : inner i ↔ Inner i := by
  cases i <;> simp [inner,Inner]
theorem direct {i : BTree V} (n : ¬inner i) : ∃ v, i = .tip v := by
  cases i with
  | tip v => exact ⟨_,rfl⟩
  | fork => exact (n rfl).elim

theorem cherry_eq (x : cherry t) :
    ∃ v i j : V, ∃ a b : ℝ, t = .fork v (.tip i) a (.tip j) b := by
  cases t with
  | tip => cases x
  | fork v i a j b =>
    cases i with
    | fork => cases x
    | tip s =>
      cases j with
      | tip u => exact ⟨v,s,u,a,b,rfl⟩
      | fork => cases x

theorem cherry_inner (x : cherry t) : Inner t := by
  obtain ⟨_,_,_,_,_,rfl⟩ := cherry_eq x
  trivial

theorem cherry_height (x : cherry t) (ht : t.Nonneg) (hw : 0 ≤ w) :
    Early.heightAfter t w = 0 := by
  obtain ⟨v,u,y,a,b,rfl⟩ := cherry_eq x
  let c := Early.Site.mk v (.tip u) a (.tip y) b w
  have k : c.k ≤ c.u+c.v' := (min_le_right ..).trans (min_le_left ..)
  change c.U = 0
  have eq : c.u = max 0 (0-a) := rfl
  have e : c.v' = max 0 (0-b) := rfl
  have l : 0 ≤ a := ht.2.1
  have r : 0 ≤ b := ht.2.2.2
  rw [eq,e,max_eq_left (by linarith : 0-a ≤ 0),max_eq_left (by linarith : 0-b ≤ 0)] at k
  have s : 0 ≤ c.z := le_min hw (by change 0 ≤ a+0;linarith)
  exact max_eq_left (by linarith)

variable [DecidableEq V] {A : World V ι} {R : ℝ} {S : Finset V}

theorem cherry_rates (m : A.Region t) (x : cherry t) :
    A.rate t ≤ 2 ∧ A.slice t = 1 ∧ δ ≤ A.load t := by
  obtain ⟨v,i,j,a,b,rfl⟩ := cherry_eq x
  have hi : i ∈ A.U := m.left.rep
  have hj : j ∈ A.U := m.right.rep
  have q : A.rate (.fork v (.tip i) a (.tip j) b) = A.μ {i,j} := by
    simp [World.rate]
  have e := q.trans_le (pair_mu hi hj).2
  exact ⟨e,θ_cherry m.positive e,I_two.ge.trans (I_decreasing m.positive e)⟩

theorem flat_cherry (x : cherry t) (l : ℝ) :
    sites t l = if l ≤ t.near then labels t else ∅ := by
  obtain ⟨v,i,j,a,b,rfl⟩ := cherry_eq x
  simp only [sites,reach,step,inner,Bool.false_eq_true,ite_false,sub_zero,sub_nonneg,
    labels_fork,labels_tip]
  split <;> simp

theorem cherry_contact (x : cherry t) (u : ¬Disjoint (labels t) S) : Active S t 0 := by
  obtain ⟨v,i,j,a,b,rfl⟩ := cherry_eq x
  simp only [labels_fork,labels_tip,disjoint_union_left,disjoint_singleton_left,
    not_and_or,not_not] at u
  exact u.elim .left .right

theorem cherry_reach (x : cherry t) (v : V) (l : v ∈ labels t) (h : t.near ≥ a) :
    v ∈ sites t a := by rw [flat_cherry x,ite_eq_left h];exact l

theorem cherry_serve (x : cherry t) (ht : t.Nonneg) (sz : t.cost ≤ R)
    (u : ¬Disjoint (labels t) S) (m : wet S t) (a : ℝ) :
    (pair R S t a).wait ≤ a := by
  rw [pair,Port.edge_wait]
  linarith [(cherry_contact x u).bound ht sz m]

theorem cherry_send (x : cherry t) (ht : t.Nonneg) (sz : t.cost ≤ R)
    (u : ¬Disjoint (labels t) S) (m : wet S t) (a : ℝ) :
    Early.slack t a ≤ (pair R S t a).premium := by
  obtain ⟨v,i,j,h,k,eq⟩ := cherry_eq x
  have union := u
  rw [eq] at union
  simp only [labels_fork,labels_tip,disjoint_union_left,disjoint_singleton_left,
    not_and_or,not_not] at union
  exact cherry_refund union _ eq ht sz m

end
end DD.Late
