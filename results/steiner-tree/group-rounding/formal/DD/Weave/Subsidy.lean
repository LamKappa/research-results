import DD.Weave.Rights
import DD.Weave.Shared
/-! The two thirds not sent down a side request are kept once, at
the parent's measured width. -/
namespace DD.Weave
open Early KSum Finset Budget Price Twig Clock
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι}
    {c : Site V} {z : V} {l : ℝ}

def sideRisk (A : World V ι) (c : Site V) (z : V) :=
  A.hold c.first c.second + A.hold c.first z + A.hold c.second z

def funds4 (A : World V ι) (c : Site V) :=
  sideMoney A c + c.fourExtra A*c.len4

theorem paired_positive (h : c.OK A) :
    0 ≤ c.bns A 1 ∧ c.bns A 1 ≤ c.bns A 0 := by
  have i := h.part.left.sub (hits c.i)
  have j := h.part.right.sub (hits c.j)
  have p := World.pay_pair i j
  constructor
  · exact (mul_nonneg (by norm_num : (0:ℝ)≤3) p.1).trans p.2.1
  unfold Site.bns World.paidPair bonus
  refine Budget.compare (by fun_prop) (by fun_prop) ?_
  intro t ht
  have x : 0 ≤ A.co (trigger c.i) (trigger c.j) t := by
    rw [World.co_eq i j];exact excess_nn A.rates.toCover ht.1.le i j
  rw [pow_one,pow_zero,one_mul]
  unfold World.co at x
  linarith only [mul_le_of_le_one_left (mul_nonneg (sq_nonneg (q t)) x) (p_le ht.1.le)]

theorem pair_dollars (h : c.OK A) :
    c.bns A 1*c.o ≤ Budget.early (c.pressure A) := by
  have d : 0 ≤ c.overlapPay := le_min h.overlap_range.1 (sub_nonneg.mpr
    ((min_le_right ..).trans (min_le_left ..)))
  linarith only [Site.mixed_cost h,
    mul_le_mul_of_nonneg_right (paired_positive h).2 d]

theorem subsidy (h : c.OK A) (s : z = trigger c.i ∨ z = trigger c.j)
    (k : A.extra c.tree = 0) :
    sideRisk A c z ≤ c.fourExtra A + 2/3*c.bns A 1 := by
  have a : c.first ∈ A.U := h.part.left.rep
  have b : c.second ∈ A.U := h.part.right.rep
  have i := h.part.left.sub (hits c.i)
  have j := h.part.right.sub (hits c.j)
  rw [sideRisk,Site.fourExtra,Site.common,k,mul_zero,sub_zero,Site.bns]
  rcases s with rfl|rfl
  · exact lateral a b i j
  · have v := lateral a b j i
    rw [World.paidPair,show ({trigger c.j,trigger c.i}:Finset V) = {trigger c.i,trigger c.j}
      by ext; simp [or_comm]] at v
    exact v

theorem partial_earn (h : c.OK A) (s : z = trigger c.i ∨ z = trigger c.j)
    (k : A.extra c.tree = 0) (v : 0 ≤ l) (u : l ≤ c.len4) :
    1/3*(west c + east c) + sideRisk A c z*l ≤ funds4 A c := by
  have o : l ≤ c.o := by
    refine u.trans (max_le h.overlap_range.1 (sub_le_self _ ?_))
    exact add_nonneg (height_nn ..) (height_nn ..)
  have p := mul_le_mul_of_nonneg_right (subsidy h s k) v
  have y := mul_le_mul_of_nonneg_left o (paired_positive h).1
  have x := mul_le_mul_of_nonneg_left u h.four_nn
  have e := six h
  rw [funds4]
  unfold sideMoney at e ⊢
  linarith only [p,y,x,pair_dollars h,(children0 h).1,(children0 h).2,e]

theorem full_earn (h : c.OK A) : west c + east c ≤ funds4 A c :=
  (six h).trans (le_add_of_nonneg_right (mul_nonneg h.four_nn (le_max_left ..)))

end
end DD.Weave
