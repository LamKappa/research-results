import DD.Late.Caps
import DD.Late.Insert
import DD.Early.Goods
namespace DD.Late
open Finset Budget Clock Price
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {i j k : V} {t : ℝ}

theorem rate_join (A : World V ι) (B C : Finset V) :
    A.μ (B ∪ C) ≤ A.μ B + A.μ C := by
  unfold World.μ mu
  rw [← sum_add_distrib]
  refine sum_le_sum fun a ha => ?_
  simp only [disjoint_union_left]
  split_ifs <;> first | linarith [A.rates.nonneg a ha] | tauto

theorem see (A : World V ι) (B : Finset V) (t : ℝ) :
    visits A B t = 1-A.mean t (clear B) := by
  unfold visits live;rw [Lin.sub,A.const]

theorem solo_visits (hi : i ∈ A.U) (t : ℝ) : visits A {i} t = p t := by
  have e : live {i} = missed i := by
    funext S; by_cases h : i ∈ S <;> simp [live,clear,missed,h]
  rw [visits,e]
  exact mean_miss A.rates.toCover hi t

theorem pair_visits (hi : i ∈ A.U) (hj : j ∈ A.U) (t : ℝ) :
    visits A {i,j} t = reachCap 2 t - A.co i j t := by
  rw [see,World.co_eq hi hj]
  have k : A.mean t (clear {i,j}) = q t^2 + excess A.J A.G A.x t i j :=
    Four.pair_clear A.rates.toCover hi hj _
  rw [k,reachCap];ring

theorem visits_eq (hi : i ∈ A.U) (hj : j ∈ A.U) (t : ℝ) :
    visits A {i,j} t = 2*p t-decay (A.μ {i,j}) t := by
  rw [pair_visits hi hj,World.co_eq hi hj,excess,World.μ,reachCap,q,p];ring

theorem within (hi : i ∈ A.U) (hj : j ∈ A.U) {n : ℕ} (hn : 2 ≤ n) (ht : 0 ≤ t) :
    visits A {i,j} t ≤ reachCap n t := by
  rw [pair_visits hi hj,World.co_eq hi hj]
  exact (sub_le_self _ (excess_nn A.rates.toCover ht hi hj)).trans (cap_mono hn ht)

theorem cash_pair (hi : i ∈ A.U) (hj : j ∈ A.U) {n : ℕ} (hn : 2 ≤ n) :
    more A 0 n {i,j} = e - A.hold i j := by
  have r : outlook A 0 n {i,j} = pv 0 (reachCap 2) - pv 0 (A.co i j) := by
    rw [outlook,← Lin.sub]
    apply pv_congr
    intro t ht
    rw [capped,min_eq_right (within hi hj hn (ptime ht)),pair_visits hi hj]
  rw [more,r,ite_eq_left (insert_nonempty ..),show (2:ℕ) = 1+1 from rfl,shift_cap,
    show reachCap 1 = p from funext cap_one,pv_p1,pv0 (A.co i j)]
  change _ = e - late (fun t => p t*A.co i j t)
  ring

theorem single_cov (hi : i ∈ A.U) (hj : j ∈ A.U) {n : ℕ} (hn : 1 ≤ n) (ht : 0 ≤ t) :
    covariance A n i {j} t = A.co i j t := by
  have e := solo_visits hj t
  have u : eligible A n {j} t = missed j := by
    funext S
    rw [eligible,portion,e,ite_eq_left (cap_low hn ht),one_mul]
    by_cases h : j ∈ S <;> simp [live,clear,missed,h]
  rw [covariance,u,capped,e,min_eq_right (cap_low hn ht),World.co_eq hi hj]
  have p1 : A.mean t (fun S => missed i S*missed j S) =
      decay (A.μ {i,j}) t := joint_miss hi hj
  rw [p1,excess,pow_two];rfl

theorem late_pair (hi : i ∈ A.U) (hj : j ∈ A.U) {n : ℕ} (hn : 1 ≤ n) :
    totalCost A n i {j} = I (A.μ {i,j}) - δ := by
  have p0 : 0 < A.μ {i,j} := zero_lt_one.trans_le (A.rates.toCover.lower
    (S:= {i,j}) (by simp [insert_subset_iff,hi,hj]) (insert_nonempty ..))
  have id : (fun t => p t^2) = decay 2 := by
    funext t;unfold p;rw [pow_two,←decay_add];norm_num
  have np : I (A.μ {i,j}) - δ =
      late (fun t => decay (A.μ {i,j}) t - (p t)^2) := by
    rw [Lin.sub,late_price (I_formula p0),id,late_price (I_formula (by norm_num)),I_two]
  rw [np,totalCost]
  exact late_ext fun t ht => by rw [single_cov hi hj hn (ptime ht),World.co_eq hi hj];rfl

theorem joint_measured (hi : i ∈ A.U) (hj : j ∈ A.U) (hk : k ∈ A.U) :
    outlook A 0 3 {j,k} + totalCost A 3 i {j,k} =
    I (A.μ {i,j}) + I (A.μ {i,k}) - I (A.μ {i,j,k}) := by
  have a := A.last_miss (B:={i,j}) (by simp [insert_subset_iff,hi,hj]) (insert_nonempty ..)
  have b := A.last_miss (B:={i,k}) (by simp [insert_subset_iff,hi,hk]) (insert_nonempty ..)
  have c := A.last_miss (B:={i,j,k}) (by simp [insert_subset_iff,hi,hj,hk]) (insert_nonempty ..)
  rw [←a,←b,←c,←Lin.add,←Lin.sub,outlook,pv0,totalCost,←Lin.add]
  change _ = late (fun t => A.mean t _)
  apply late_ext
  intro t ht
  have u : eligible A 3 {j,k} t = live {j,k} := by
    funext S
    rw [eligible,portion,ite_eq_left (within hj hk (by decide) (ptime ht)),one_mul]
  rw [covariance,u,add_sub_cancel]
  apply A.cut
  intro S _
  by_cases x : i ∈ S <;> by_cases y : j ∈ S <;> by_cases e : k ∈ S <;>
    norm_num [missed,live,clear,unmarked,insert_subset_iff,x,y,e]
end
end DD.Late
