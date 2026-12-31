import DD.Late.Tangent
import DD.Late.Pairs
import DD.Late.CashScalar
import DD.Late.Access
/-! Exact prices for one receiving cherry, including its covariance.
The symbol m always denotes the three actual labels' joint hit rate. -/
namespace DD.Late
open Price KSum Finset Clock Twig Budget
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι} {a b c : V}

theorem pair_cost (hb : b ∈ A.U) (hc : c ∈ A.U) :
    outlook A 0 3 {b,c} = 2*δ - I (1+A.μ {b,c}) := by
  have z := zero_lt_one.trans_le (pair_mu hb hc).1
  have poly : (0:ℝ) < 1+A.μ {b,c} := by linarith
  rw [outlook,pv0,←nt0,←late_price (I_formula poly),←Lin.mul,←Lin.sub]
  apply late_ext
  intro t ht
  rw [capped,min_eq_right (within hb hc (by decide) (ptime ht)),visits_eq hb hc,
      decay_add,density,p]
  ring

theorem three_cash (ha : a ∈ A.U) (hb : b ∈ A.U) (hc : c ∈ A.U) :
    let m := A.μ {a,b,c}
    let K := I (A.μ {a,b}) + I (A.μ {a,c}) - 2*max (I m) δ
    0 ≤ K ∧ totalCost A 3 a {b,c} ≤ K + Δ m := by
  intro m K
  have mk : m ≤ 1+A.μ {b,c} := by
    have q := rate_join A {a} {b,c}
    rw [A.one ha,Finset.singleton_union] at q
    exact q
  have q1 : A.μ {a,b} ≤ m := A.rates.toCover.mono (by simp [insert_subset_iff])
  have q2 : A.μ {a,c} ≤ m := A.rates.toCover.mono (by simp [insert_subset_iff])
  have p1 := pair_mu ha hb
  have p2 := pair_mu ha hc
  have p3 := pair_mu hb hc
  have z1 := zero_lt_one.trans_le p1.1
  have z2 := zero_lt_one.trans_le p2.1
  have mp := z1.trans_le q1
  have x1 := max_le (I_decreasing z1 q1) (I_two.ge.trans (I_decreasing z1 p1.2))
  have x2 := max_le (I_decreasing z2 q2) (I_two.ge.trans (I_decreasing z2 p2.2))
  have h0 := I_decreasing mp mk
  have h1 := (I_decreasing (by norm_num : (0:ℝ)<2)
    (by linarith [p3.1] : 2 ≤ 1+A.μ {b,c})).trans I_two.le
  have key := joint_measured ha hb hc
  rw [pair_cost hb hc] at key
  change _ + _ = _ + _ - I m at key
  unfold K
  refine ⟨by linarith,?_⟩
  rcases le_total (I m) δ with hi|hi
  · rw [Δ,max_eq_left (sub_nonpos.mpr hi),max_eq_right hi];linarith
  · rw [Δ,max_eq_right (sub_nonneg.mpr hi),max_eq_left hi];linarith

theorem full_pair (hb : b ∈ A.U) (hc : c ∈ A.U) :
    let q := interference A 3 b {c}
    0 ≤ A.hold b c ∧ A.hold b c ≤ q ∧ q ≤ Δ (A.μ {b,c})/3 := by
  intro q
  have c0 := costs hb 3 {c}
  have s0 : toll A 0 3 b {c} = A.hold b c := by
    rw [toll,pv0,World.hold,refund]
    exact late_ext fun t ht => by rw [single_cov hb hc (by decide) (ptime ht)];rfl
  rw [←s0]
  refine ⟨toll_pos hb 0 3 _,?_,?_⟩
  · dsimp only [q]
    rw [paid_back,ite_eq_left rfl]
    exact le_add_of_nonneg_right (toll_pos hb ..)
  · rw [light_pair hb hc,← late_pair hb hc (n:=3) (by decide)]
    exact c0.2

theorem cherry_mass {R : ℝ} {g : Finset V → ℝ} {l : ℝ}
    (support : Supports {a,b,c} g a {b,c} l)
    (safe : A.Saving g R) (hl : 0 < l)
    (ha : a ∈ A.U) (hb : b ∈ A.U) (hc : c ∈ A.U) :
    let m := A.μ {a,b,c}
    let want := 2 * max 0 (δ-I m) + max 0 (interference A 3 a {b,c} - Δ m/3)
    let bank := A.cutback g (allocation m) l
    want ≤ bank ∧ want + 19/1000*θ m ≤ bank + 2/3*Δ (A.μ {b,c}) := by
  intro m want bank
  have ac : ({a,b,c} : Finset V) ⊆ A.U := by simp [insert_subset_iff,ha,hb,hc]
  have bc : ({b,c} : Finset V) ⊆ A.U := by simp [insert_subset_iff,hb,hc]
  have pos : 0 < m := zero_lt_one.trans_le (A.rates.toCover.lower ac (insert_nonempty ..))
  have yp := zero_lt_one.trans_le (pair_mu hb hc).1
  have inc : A.μ {b,c} ≤ m := A.rates.toCover.mono (by simp)
  obtain ⟨pn,fee⟩ := three_cash ha hb hc
  have pay := bound_interest (k:=3) (Or.inl rfl) ha bc
  have lv := support.lower safe hl ac (insert_nonempty ..) 3
  rw [joint_measured ha hb hc] at lv
  have discount := (costs ha 3 {b,c}).2
  refine cherry_scalar pos (triple_mu_le A.rates.toCover ha hb hc) yp inc ?_
    fee discount pay (triple_rebate ha hb hc) pn
  change _ + _ - I m - I m ≤ _ at lv
  rcases le_total δ (I m) with f|f
  · rw [max_eq_left (sub_nonpos.mpr f),max_eq_left f];linarith
  · rw [max_eq_right (sub_nonneg.mpr f),max_eq_right f];linarith
end
end DD.Late
