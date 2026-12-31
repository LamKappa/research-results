import DD.Weave.Rights
import DD.Weave.Report

/-! Simultaneous transfer and a fresh pair of labels before the
delayed second contact. The two intervals cannot overlap on this arm. -/
namespace DD.Weave
open KSum Finset Price Twig Early Budget Clock Tile
noncomputable section

theorem holder {σ : ℝ} (lo : 0 ≤ σ) (hi : σ ≤ 1) :
    Budget.refund σ ≤ σ*e := by
  have q1 : Late.pv 0 (fun t => q t*p t) = e :=
    (Late.pv_shift 0 p).trans Late.pv_p1
  have f : Budget.refund σ = Late.pv 0 (coin σ) := (Late.pv0 _).symm
  rw [f,←q1,←Lin.mul]
  refine Late.pv_mono (c:=1) 0 ?_ ?_
  · intro t _
    have z := chord_decay (sub_nonneg.mpr hi) (sub_le_self _ lo) t
    have u := mul_le_mul_of_nonneg_left z (p_pos t).le
    rw [p] at u
    rw [←decay_add,show 1+(1-σ) = 2-σ by ring] at u
    rw [coin,q,p]
    linarith only [u]
  · intro t g
    have u := Late.ptime g
    have v : σ*(q t*p t) ≤ 1 :=
      (mul_le_of_le_one_left (mul_nonneg (q_pos u) (p_pos t).le) hi).trans
        ((mul_le_of_le_one_left (p_pos t).le (Late.q_hi t)).trans (p_le u))
    exact (sub_le_self _ (coin_high lo hi u).1).trans v

variable {V ι : Type} [DecidableEq V] {A : World V ι} {c : Site V}
   {t : BTree V} {w g l r : ℝ}

def wind (A : World V ι) (c : Site V) := e*(1-c.same A)

theorem chance (h : c.OK A) : 0 ≤ wind A c :=
  mul_nonneg e_pos.le (sub_nonneg.mpr h.same_range.2)

theorem extra_wind (h : c.OK A) (x : c.first ∈ Late.sites c.tree l)
    (y : c.second ∈ Late.sites c.tree l) : wind A c ≤ Late.extra A c.tree 4 l := by
  have d : ({c.first,c.second}:Finset V) ⊆ Late.sites c.tree l := by
    simp [insert_subset_iff,x,y]
  have k := Late.more_mono (n:=0) (k:=4) (by decide : 1≤4) le_rfl d
    (Late.spots h.part l)
  rw [Late.cash_pair (show c.first ∈ A.U from h.part.left.rep)
    (show c.second ∈ A.U from h.part.right.rep) (by decide : 2≤4)] at k
  have ca : A.hold c.first c.second ≤ c.same A*e := holder h.same_range.1 h.same_range.2
  rw [wind,Late.extra]
  linarith only [ca,k]

theorem slab_bound (x y : ℝ) : Budget.Bound (slab x y) y 1 := by
  refine ⟨fun t _ u => ite_eq_right (fun m => u.not_ge m.2),?_⟩
  intro t _
  rw [slab];split <;> norm_num

theorem Prong.refill (h : Prong A c t w g) (delay : doorstep t ≤ l+g)
    (l0 : 0 ≤ l) (p : ∀ x, 0 < x → x ≤ r → wind A c ≤ Late.extra A c.tree 4 x) :
    Late.part A t 3 (doorstep t) - (e+e₃)*g + wind A c*max 0 (r-l) ≤
      Late.bulk A c.tree 4 := by
  have raw := Late.safe_three h.child
  have value := Late.safe_extra h.root.head.part (by decide : 1≤4) (by decide)
  have sum := ((raw.cut (doorstep t)).drop h.g0).add
    ((slab_bound l r).scale (chance h.root.head))
  have chk := sum.compare value
  have cover : ∀ x, 0 < x →
      Simple.strip (Late.extra A t 3) (doorstep t) (x+g) + wind A c * slab l r x ≤
        Late.extra A c.tree 4 x := by
    intro x hx
    rw [slab]
    split
    · rename_i u
      have g : doorstep t < x+g := delay.trans_lt (by linarith [u.1])
      rw [Simple.strip,ite_eq_right g.not_ge,zero_add,mul_one]
      exact p _ hx u.2
    · rw [mul_zero,add_zero,Simple.strip]
      split
      · exact Late.more_mono (by decide : 1≤4) (by decide : 3≤4)
          (h.reaches x) (Late.spots h.root.head.part x)
      · exact value.nonneg hx
  have q := chk cover
  rw [Lin.add,Lin.mul,clip_length l0,(Late.ex_simple A t 3).shift h.g0] at q
  have f := (raw.cut (min (doorstep t) g)).width_bounds.2
  have u := mul_le_mul_of_nonneg_left (max_le h.g0 (min_le_right (doorstep t) g))
    (add_nonneg e_pos.le e₃_pos.le)
  rw [Late.part,Late.bulk]
  linarith only [q,f,u]

theorem price_new {x : ℝ} (h : c.OK A) (x0 : 0 ≤ x) :
    min (13/2000*x) (3/5*E*c.o) ≤ wind A c*x/2 + sigmaCharge A c := by
  have z := h.same_range
  have k := Price.extra_lower.2.2.1
  have q : 13/2000*x ≤ e*x/2 := by
    linarith only [mul_le_mul_of_nonneg_right k.le x0]
  have s := mul_le_mul_of_nonneg_left
    ((min_le_left (13/2000*x) (3/5*E*c.o)).trans q) (sub_nonneg.mpr z.2)
  have d := mul_le_mul_of_nonneg_left (min_le_right (13/2000*x) (3/5*E*c.o)) z.1
  rw [wind,sigmaCharge]
  linarith only [s,d]
end
end DD.Weave
