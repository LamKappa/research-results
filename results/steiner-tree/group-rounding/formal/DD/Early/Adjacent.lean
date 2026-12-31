import DD.Early.Coin
namespace DD.Early
open Finset Clock Price Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {a b c d : V}

/-- The C-side trigger is c. Only the pair money on c,d needs to
compensate the four-mark reading. The other arm keeps one third. -/
theorem lateral (ha : a ∈ A.U) (hb : b ∈ A.U) (hc : c ∈ A.U) (hd : d ∈ A.U) :
    A.hold a b + A.hold a c + A.hold b c ≤
    premium A a b (clear {c,d}) + 2/3*A.paidPair c d 1 := by
  have bound :
      1/3*(A.paidPair a b 1 + A.paidPair a c 1 + A.paidPair b c 1) ≤
      premium A a b (clear {c,d}) + 2/3*A.paidPair c d 1 := by
    rw [premium_eq]
    unfold World.paidPair bonus
    rw [← Lin.add,← Lin.add,← Lin.mul,← Lin.mul,← Lin.add]
    refine Budget.compare (by fun_prop) (by fun_prop) ?_
    intro t ht
    have s := ht.1.le
    have f1 := edge_four ha hb hc hd s
    have f2 := edge_four ha hc hb hd s
    have f3 := edge_four ha hd hb hc s
    rw [extra4,show ({a,c,b,d}:Finset V)={a,b,c,d} by ext;simp;tauto] at f2
    rw [extra4,show ({a,d,b,c}:Finset V)={a,b,c,d} by ext;simp;tauto] at f3
    have p0 := (p_pos t).le
    have w : p t/3 ≤ 1-2*p t/3 := by linarith [p_le s]
    have n {i j} (x : i ∈ A.U) (y : j ∈ A.U) : 0 ≤ q t^2*A.co i j t := by
      rw [World.co_eq x y]
      exact mul_nonneg (sq_nonneg _) (excess_nn A.rates.toCover s x y)
    have z1 := mul_le_mul_of_nonneg_left f1 (show 0 ≤ 1-2*p t/3 by linarith)
    have z2 := mul_le_mul_of_nonneg_left f2 (show 0 ≤ p t/3 by linarith)
    have z3 := mul_le_mul_of_nonneg_left f3 (show 0 ≤ p t/3 by linarith)
    have z4 := mul_le_mul_of_nonneg_right w (n ha hb)
    have z5 := mul_nonneg p0 (n hb hd)
    have z6 := mul_nonneg p0 (n ha hd)
    rw [split4 hc hd]
    unfold extra4 at z1 ⊢
    unfold World.co at z1 z2 z3 z4 z5 z6 ⊢
    simp only [pow_one]
    linarith only [z1,z2,z3,z4,z5,z6]
  linarith only [bound,(World.pay_pair ha hb).2.1,(World.pay_pair ha hc).2.1,
    (World.pay_pair hb hc).2.1]

theorem weak_split {θ R a b : ℝ}
    (l : 0 ≤ θ) (u : θ ≤ 1) (g : R ≤ a) (k : 36/1000*θ ≤ a)
    (p : 219/10000-R ≤ b) :
    15/1000*θ + 19/1000*(1-θ) ≤ a + (1-θ)*b := by
  have v := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr u)
  have w := mul_le_mul_of_nonneg_left k l
  have t := mul_le_mul_of_nonneg_left p (sub_nonneg.mpr u)
  linarith only [v,w,t,sq_nonneg (θ-179/720)]

theorem strong_split {θ R a b : ℝ}
    (l : 0 ≤ θ) (u : θ ≤ 1) (g : 29/10*R ≤ a) (k : 1/10*θ ≤ a)
    (p : 219/10000-R ≤ b) :
    (15/1000+45/1000)*θ + 19/1000*(1-θ) ≤ a + (1-θ)*b := by
  have v := mul_le_mul_of_nonneg_left g (sub_nonneg.mpr u)
  have w := mul_le_mul_of_nonneg_left k (show 0 ≤ 19+10*θ by linarith)
  have t := mul_le_mul_of_nonneg_left p (sub_nonneg.mpr u)
  linarith only [v,w,t,l,u,sq_nonneg θ]

end
end DD.Early
