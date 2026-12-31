import DD.Weave.Prong
import DD.Weave.Measured

namespace DD.Weave
open Price KSum Twig Early Tile Tile.Kind Budget Finset
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c : Site V} {t : BTree V} {l w g : ℝ}

theorem immediate_first (h : A.Region t) (cost : 0 ≤ l) (b : immediate t) :
    t.rep ∈ Late.reach t l := by
  cases t with
  | tip => cases b
  | fork v i a j d =>
    cases i with
    | fork => cases b
    | tip u =>
      rw [rep_first h.sorted,Late.reach]
      refine mem_union_left _ ?_
      simp [Late.step,Late.inner,Late.reach,cost,BTree.rep]

omit [DecidableEq V] in
theorem height_same (t : BTree V) (w : ℝ) : heightAfter t w = freeFall t w := by
  cases t <;> rfl

omit [DecidableEq V] in
theorem floor0 (t : BTree V) (w : ℝ) : 0 ≤ freeFall t w :=
  (height_nn t w).trans_eq (height_same t w)

namespace Prong
variable (h : Prong A c t w g)
include h

theorem report (b : immediate t) (d : l ≤ c.left-w) :
    t.rep ∈ Late.sites c.tree l := by
  refine h.reaches _ (immediate_first h.child ?_ b)
  linarith only [h.delay,d]

theorem middle {u : ℝ} (k : l ≤ c.left-(w+u)) (m : t.rep ∈ Late.reach t u) :
    t.rep ∈ Late.sites c.tree l :=
  h.reaches _ (Late.reach_mono _ (show u ≤ t.near-(l+g) by linarith only [h.delay,k]) m)

theorem cherry_letters (k : Late.cherry t) (x : 0 < l) (v : l ≤ max 0 (c.left-w)) :
    t.rep ∈ Late.sites c.tree l ∧ trigger t ∈ Late.sites c.tree l := by
  have q := h.promoted k _ x ((le_max_iff.mp v).resolve_left x.not_ge)
  exact ⟨q (World.rep_in _),q (hits _)⟩
end Prong

theorem report_time (h : A.Region t) (u : backlogOf t < 3) :
    t.rep ∈ Late.reach t (if backlogOf t = 2 then t.near/10 else 0) := by
  by_cases k : immediate t
  · exact immediate_first h (by split;exact div_nonneg (t.near_nonneg h.legal) (by norm_num);exact le_rfl) k
  cases t with
  | tip => exact False.elim ((lt_irrefl (3:ℕ)) u)
  | fork v i a j b =>
    cases j with
    | fork =>
      cases i with
      | tip => exact (k rfl).elim
      | fork => exact False.elim ((lt_irrefl (3:ℕ)) u)
    | tip z =>
      cases i with
      | tip => exact False.elim ((lt_irrefl (3:ℕ)) u)
      | fork c p α q β =>
        let i := BTree.fork c p α q β
        let t := BTree.fork v i a (.tip z) b
        have eq : backlogOf t = backlog t.near (face (Late.near i a) (slack i a))
            false (Late.cherry i) := rfl
        have special : Late.cherry i ∧ 10*face (Late.near i a) (slack i a) ≤ t.near := by
          change backlogOf t < 3 at u
          rw [eq] at u
          by_contra p
          simp [backlog,p] at u
        have d : backlogOf t = 2 := by simp [eq,backlog,special.1,special.2]
        have le : a ≤ i.near := by
          have y := special.2
          have e : t.near = a+i.near := near_first h.sorted
          rw [e,face,Late.near,slack,remain] at y
          by_contra! u
          rw [max_eq_left (by linarith)] at y
          linarith [h.legal.2.1,i.near_nonneg h.left.legal]
        have a0 : a ≤ t.near/10 := by
          have y := special.2
          rw [face,Late.near,slack,remain,max_eq_right (sub_nonneg.mpr le)] at y
          linarith
        have g : t.rep = i.rep := rep_first h.sorted
        change t.rep ∈ Late.reach t (if backlogOf t = 2 then t.near/10 else 0)
        rw [d,ite_eq_left rfl,g]
        apply mem_union_left
        have e := Late.step_le i (.tip z) h.legal.2.1 b
        have sub : 0 ≤ t.near/10-Late.step i (.tip z) a b := by linarith
        have rule (s : BTree V) (ch : Late.cherry s) (sorted : Sorted s) (x : ℝ) (m : 0 ≤ x) :
            s.rep ∈ Late.reach s x := by
          obtain ⟨_,_,_,_,_,rfl⟩ := Late.cherry_eq ch
          rw [rep_first sorted,Late.reach]
          apply mem_union_left
          simp [Late.reach,Late.step,Late.inner,BTree.rep,m]
        exact rule i special.1 h.left.sorted _ sub
end
end DD.Weave
