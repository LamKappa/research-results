import DD.Weave.Trio
/-! Two consecutive direct-leaf posts followed by a cherry. Costs for
two overlapping ancestors see the same covariance at the lower post;
the double debit is bounded by p+pq, exactly as in §6.1. -/
namespace DD.Weave.Wire
open KSum Twig Late Early Clock Finset Budget Price
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c y : Site V} {t : BTree V} {z u : V} {w l b : ℝ}

theorem at_zero (h : Wire A c z t w) : distance c.tree = 0 := by
  have n := distance_nn h.head.part.legal
  have k : distance c.tree ≤ 0 := by
    rcases h.lone with ⟨p,_,_⟩|⟨p,_,_⟩
    · unfold Site.tree;rw [p,distance]
      exact (min_le_left ..).trans (by simp [Late.step,Late.inner,distance])
    · unfold Site.tree;rw [p,distance]
      exact (min_le_right ..).trans (by simp [Late.step,Late.inner,distance])
  exact le_antisymm k n

theorem stronger (h : Wire A c z t w) (zero : distance t=0) :
    max 0 (delay c t w) = reachCost c.left w (floorLeaf t w) := by
  rw [delay,space,zero,sub_zero,slide,show t.near-(t.near+
      DD.reduced w (floorLeaf t w) c.left-c.left) =
    c.left-DD.reduced w (floorLeaf t w) c.left by ring]
  exact exact_reach h.head.x0 h.length _

theorem at_cherry (h : Wire A c z t w) (ch : Late.cherry t) :
    max 0 (delay c t w) = max (ordinary c.left w) (min c.left (slack t w)) := by
  rw [h.stronger (Late.zero_first ch),floor_pair ch,cherry_stop h.head.x0 h.length]
  rfl

theorem first_pair (h : Wire A c z t w) (ch : Late.cherry t)
    (hl : l ≤ c.left-w) :
    e₃ ≤ more A 1 2 (Late.sites c.tree l) +
      borrow A 1 3 z t (slide t w c.left) l := by
  have v : l ≤ delay c t w := by
    have p := h.floor_space
    rw [Late.zero_first ch,sub_zero] at p
    exact hl.trans p
  have y := more_step (n:=1) (k:=3) (j:=2) (by decide) (by decide) h.home
    (h.reaches (v.trans h.space_le)) (visit v) 1
  rw [show (1+1:ℕ)=2 from rfl,pv_p2] at y
  exact (le_add_of_nonneg_right (more_nn (by decide) 2 (spots h.child _))).trans y

theorem rebase (h : Wire A c z t w) (ch : Late.cherry t) {d : ℝ} (dn : 0 ≤ d) :
    width (fun l => borrow A 1 3 z t (slide t w c.left) (l+d)) ≤ spare A c z t w := by
  let g := borrow A 1 3 z t (slide t w c.left)
  have k := toll_bound A 3 1 z t (slide t w c.left) h.home
  have simple : Simple g := ((reach_simple t t.near).map
    (toll A 1 3 z)).delay (slide t w c.left)
  have edge (x) (u : space t - slide t w c.left < x) : g x = 0 := by
    dsimp only [g,borrow]
    rw [empty (show space t < x+slide t w c.left by linarith),toll_zero]
  rw [spare,ite_eq_left (cherry_next ch),rent]
  change width (fun l => g (l+d)) ≤ width g
  rw [simple.finite_shift dn edge]
  exact sub_le_self _ (k.cut _).nn

theorem defer (h : Wire A c z y.tree y.w) (k : Wire A y u t w) (ch : Late.cherry t) :
    let B := max 0 (delay c y.tree y.w)
    e*B + e₃*max 0 (B-w) ≤
      bulk A c.tree 3 + debt A c z y.tree y.w + spare A y u t w := by
  intro B
  have dn := h.offset
  have w0 := k.length
  by_cases pos : 0 < B
  · have hb : B ≤ delay c y.tree y.w := by
      have e : 0 < delay c y.tree y.w := (lt_max_iff.mp pos).resolve_left (lt_irrefl _)
      exact (max_eq_right e.le).le
    let d := slide y.tree y.w c.left
    have f := (toll_bound A 3 1 u t (slide t w y.left) k.home).drop dn
    have value := h.third (R:=B-w) (Q:=B) f hb le_rfl (sub_le_self _ w0)
    have width3 : ∀ l, 0 < l → l ≤ B-w → l+d ≤ y.left-w := by
      have e : delay c y.tree y.w = y.left-d := by
        rw [delay,space,k.at_zero,k.head.sort,sub_zero]
      intro l _ le;linarith
    have fee := value (fun l e le => k.first_pair ch (width3 l e le))
    rw [max_eq_right pos.le] at fee
    exact fee.trans (add_le_add (add_le_add (crop_le h.head.part (by decide : 1≤3)
      (by decide) _) le_rfl) (k.rebase ch dn))
  · have le := le_of_not_gt pos
    have e : B = 0 := le_antisymm le (le_max_left ..)
    rw [e,max_eq_left (by linarith : (0:ℝ)-w ≤ 0),mul_zero,mul_zero,zero_add]
    exact add_nonneg (add_nonneg (safe_three h.head.part).nn h.debt_pos) k.spare_pos

end
end DD.Weave.Wire
