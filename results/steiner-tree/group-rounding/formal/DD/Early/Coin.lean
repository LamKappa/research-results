import DD.Early.AllClear
/-! Payment from one and the same four-leaf excess, using all three
pairings only as lower bounds on a single number. -/
namespace DD.Early
open Budget Price Clock
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {a b c d : V}

@[fun_prop] theorem cont_co (A : World V ι) (a b : V) :
    Continuous (A.co a b) := cont_coin _

theorem floor_four (ha : a ∈ A.U) (hb : b ∈ A.U) (hc : c ∈ A.U) (hd : d ∈ A.U)
    (i : ℕ) :
    A.paidPair a b i + A.paidPair c d i ≤
      Budget.early (fun t => (p t)^i * extra4 A a b c d t) := by
  unfold World.paidPair bonus
  rw [←Lin.add]
  refine Budget.compare (by fun_prop) (by fun_prop) ?_
  intro t l
  have m := mul_le_mul_of_nonneg_left (edge_four ha hb hc hd l.1.le)
    (pow_nonneg (p_pos t).le i)
  unfold World.co at m
  linarith only [m]

theorem pairings (ha : a ∈ A.U) (hb : b ∈ A.U) (hc : c ∈ A.U)
    (hd : d ∈ A.U) (i : ℕ) :
    A.paidPair a b i + A.paidPair c d i +
    A.paidPair a c i + A.paidPair b d i + A.paidPair a d i + A.paidPair b c i ≤
      3 * Budget.early (fun t => (p t)^i * extra4 A a b c d t) := by
  have r := floor_four ha hb hc hd i
  have s := floor_four ha hc hb hd i
  have u := floor_four ha hd hb hc i
  have same1 : extra4 A a c b d = extra4 A a b c d := by
    funext x; rw [extra4,extra4,show ({a,c,b,d}:Finset V) = {a,b,c,d} by ext;simp;tauto]
  have same2 : extra4 A a d b c = extra4 A a b c d := by
    funext x; rw [extra4,extra4,show ({a,d,b,c}:Finset V) = {a,b,c,d} by ext;simp;tauto]
  rw [same1] at s;rw [same2] at u
  linarith

theorem full_paid (hc : c ∈ A.U) (hd : d ∈ A.U) (a b : V) :
    fourCost A a b c d 0 = Budget.early (extra4 A a b c d) := by
  rw [fourCost,premium_eq,World.paidPair,bonus,←Lin.add]
  congr 1;funext t
  rw [split4 hc hd,pow_zero,one_mul,World.co,sub_add_cancel]

theorem discounted (ha : a ∈ A.U) (hb : b ∈ A.U) (hc : c ∈ A.U)
    (hd : d ∈ A.U) :
    Budget.early (fun t => p t * extra4 A a b c d t) ≤ fourCost A a b c d 1 := by
  rw [fourCost,premium_eq,World.paidPair,bonus,←Lin.add]
  refine Budget.compare (by fun_prop) (by fun_prop) ?_
  intro t ht
  rw [split4 hc hd,pow_one]
  have point := edge_four ha hb hc hd ht.1.le
  have e : 0 ≤ A.co a b t := by
    rw [World.co_eq ha hb];exact excess_nn A.rates.toCover ht.1.le ha hb
  have nn : 0 ≤ extra4 A a b c d t - q t^2*A.co c d t := by
    linarith [mul_nonneg (sq_nonneg (q t)) e]
  have u := mul_nonneg (sub_nonneg.mpr (p_le ht.1.le)) nn
  rw [World.co] at u ⊢
  linarith only [u]

theorem adjacent (ha : a ∈ A.U) (hb : b ∈ A.U) (hc : c ∈ A.U)
    (hd : d ∈ A.U) :
    cross A a b c d ≤ fourCost A a b c d 1 ∧
    29/10*cross A a b c d ≤ fourCost A a b c d 0 := by
  obtain ⟨_,x1,z1⟩ := World.pay_pair ha hb
  obtain ⟨_,x2,z2⟩ := World.pay_pair hc hd
  obtain ⟨_,x3,z3⟩ := World.pay_pair ha hc
  obtain ⟨_,x4,z4⟩ := World.pay_pair hb hd
  obtain ⟨_,x5,z5⟩ := World.pay_pair ha hd
  obtain ⟨_,x6,z6⟩ := World.pay_pair hb hc
  have k := pairings ha hb hc hd 1
  have l := pairings ha hb hc hd 0
  simp only [pow_one] at k
  simp only [pow_zero,one_mul] at l
  unfold cross
  constructor
  · refine le_trans ?_ (discounted ha hb hc hd)
    linarith only [x1,x2,x3,x4,x5,x6,k]
  · rw [full_paid hc hd]
    linarith only [z1,z2,z3,z4,z5,z6,l]

end
end DD.Early
