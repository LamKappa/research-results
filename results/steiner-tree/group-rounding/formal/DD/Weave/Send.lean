import DD.Weave.Balance
import DD.Late.Projection
import DD.Late.Work
import DD.Early.Sole
namespace DD.Weave
open Twig KSum Finset Price Early Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] (A : World V ι)

def slide (t : BTree V) (w x : ℝ) :=
  t.near + DD.reduced w (floorLeaf t w) x - x

def utility (c : Site V) (z : V) (t : BTree V) (w : ℝ) :=
  Late.dues A t z (slide t w c.left)
def nights (c : Site V) (z : V) (t : BTree V) (w : ℝ) : Funds :=
  (uniform (utility A c z t w)).add
    ⟨Late.high A t w, Late.low A t (A.rate c.tree)⟩

variable {A} {R : ℝ} {c : Site V} {z : V} {t : BTree V} {w x : ℝ}

omit [DecidableEq V] in
theorem slide_nn (inner : Inner t) (ht : t.Nonneg) (le : x ≤ w+t.near) :
    0 ≤ slide t w x := by
  have h := inner_near inner ht w
  rw [slide]
  rcases le_total x (floorLeaf t w) with d|d
  · linarith [reduced_nonneg w (floorLeaf t w) x]
  · by_cases n : 0 ≤ w
    · rw [DD.reduced,max_eq_left (sub_nonpos.mpr d),min_eq_right n];linarith
    · linarith [reduced_nonneg w (floorLeaf t w) x]

omit [DecidableEq V] in
theorem slide_bound (t : BTree V) (w x : ℝ) :
    t.near ≤ x+slide t w x := by
  rw [slide];linarith [reduced_nonneg w (floorLeaf t w) x]

theorem night_price (h : c.OK A) (s : Sole c z t w) (inn : Inner t)
    (sz : c.tree.cost ≤ R) : Dark A R c (nights A c z t w) := by
  obtain ⟨y,wt⟩ := s.child h
  have inc : c.left ≤ w+t.near := by
    rcases s with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩
    · exact h.xy
    · exact le_rfl
  let g := Late.gain R c.i c.a c.j c.b
  let m := A.rate c.tree
  have ra : labels c.tree = insert z (labels t) := by
    rcases s with ⟨u,rfl,rfl⟩|⟨u,rfl,rfl⟩
    · simp [Site.tree,u]
    · rw [Site.tree,labels_fork,u,union_comm,labels_tip,singleton_union]
  have v : z ∈ A.U := h.part.sub (ra.symm ▸ mem_insert_self ..)
  have b0 : A.Saving g (max c.left c.right) := Late.saving h.part R
  have tm : t.cost ≤ R := by
    change c.i.cost+c.a+c.j.cost+c.b ≤ R at sz
    have nn := h.part.legal
    rcases s with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;>
      linarith [cost_nonneg h.part.left.legal,cost_nonneg h.part.right.legal,nn.2.1,nn.2.2.2]
  have route : Late.Route A (insert z (labels t)) z t g (max c.left c.right) (Late.next t) := by
    refine ⟨y,v,ra ▸ h.part.sub,insert_nonempty ..,Late.eligible_next t,b0,?_⟩
    intro l
    rw [←ra]
    rcases s with ⟨u,rfl,rfl⟩|⟨u,rfl,rfl⟩
    · dsimp only [g,Site.tree]
      rw [u];exact Late.left_access _ _ _ wt y.legal inn tm _
    · dsimp only [g,Site.tree]
      rw [u];exact Late.right_access _ _ _ wt y.legal inn tm _
  have active : Late.send c.i c.j := by
    rcases s with ⟨u,rfl,rfl⟩|⟨u,rfl,rfl⟩ <;>
      rw [Late.send,u,(Late.inner_iff _).mpr inn] <;> rfl
  have e := route.pooled (slide_nn inn y.legal inc) h.x0 (slide_bound ..) wt
  have key : A.μ (insert z (labels t)) = m := congrArg A.μ ra.symm
  have Δcost : A.extra c.i*c.u + A.extra c.j*c.v' = A.extra t*slack t w := by
    rcases s with ⟨u,rfl,rfl⟩|⟨u,rfl,rfl⟩
    · have le : c.u = 0 := by simp [Site.u,u,slack,remain,BTree.near,neg_nonpos.mpr h.part.legal.2.1]
      rw [le,mul_zero,zero_add];rfl
    · have le : c.v' = 0 := by simp [Site.v',u,slack,remain,BTree.near,neg_nonpos.mpr h.part.legal.2.2.2]
      rw [le,mul_zero,add_zero];rfl
  dsimp only at e
  rw [key] at e
  rw [Dark,rebate,Late.rebate,Late.quota,ite_eq_left active,levy,Δcost]
  dsimp only [nights,Funds.add,uniform,utility,World.slice,World.extra] at *
  dsimp only [g,m] at e
  linarith only [e]

end
end DD.Weave
