import DD.Weave.Report
import DD.Weave.States

namespace DD.Weave
open Price KSum Twig Early Budget Tile Tile.Kind
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {t : BTree V}

omit [DecidableEq V] in
theorem delayed {k : ℕ} (i : k < 2) (j : backlogOf t = k) (h : t.Nonneg) :
    doorstep t ≤ Job.endAt k t.near := by
  rw [backlogOf] at j
  rw [doorstep]
  cases e : info t with
  | none =>
    rw [e] at j
    change 3 = k at j;omega
  | some r =>
    rw [e] at j
    let W := face (Late.near r.arm r.w) (slack r.arm r.w)
    change backlog t.near W (immediate t) (Late.cherry r.arm) = k at j
    have u : W ≤ r.w := by
      have v : r.w = W+excess r.arm.near r.w := (arm_eq _ _).1
      exact le_trans (le_add_of_nonneg_right (excess0 r.arm.near r.w)) v.ge
    have c := queue t.near W (immediate t) (Late.cherry r.arm)
    have t0 := t.near_nonneg h
    have l : k = 0 ∨ k = 1 := by omega
    rcases l with rfl|rfl
    · change max 0 (t.near-r.w) ≤ (3/8:ℝ)*t.near
      exact max_le (by linarith) ((sub_le_sub_left u _).trans (Delay.wallA (c.1 j).2))
    · change max 0 (t.near-r.w) ≤ (3/5:ℝ)*t.near
      exact max_le (by linarith) ((sub_le_sub_left u _).trans (Delay.wallB (c.2.1 j).2.1))

omit [DecidableEq V] in
theorem offset_at (x g : ℝ) (k : ℕ) (x0 : 0 ≤ x) (le : 6*g ≤ x) (u : x ≤ 2*t.near) :
    0 ≤ Job.endAt k t.near-g := by
  rw [Job.endAt];split <;> linarith

theorem backup {c : Site V} {w g B : ℝ} (h : Prong A c t w g)
    (k : ℕ) (b : k < 3) (v : backlogOf t = k)
    (z : B ≤ c.left-Job.pushed k w t.near) (l : ℝ) (y : l ≤ B) :
    t.rep ∈ Late.sites c.tree l := by
  have m := report_time h.child (v.trans_lt b)
  rw [v] at m
  refine h.middle ((y.trans z).trans ?_) m
  simp [Job.pushed]

omit [DecidableEq V] in
theorem spread_claim (k : ℕ) (h : k < 3) (t : BTree V) :
    (Order.send k).scale t = 2/5 := by
  have z : k=0 ∨ k=1 ∨ k=2 := by omega
  rcases z with rfl|rfl|rfl <;> norm_num [Order.send,Order.scale,Order.claim]

end
end DD.Weave
