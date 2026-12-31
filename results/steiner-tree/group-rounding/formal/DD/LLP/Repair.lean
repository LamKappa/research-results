import DD.Balance
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-! Uniform repair of a weak approximate solve of the bounded-group LP.
Singleton slack pays all rows of cardinality at least three, while the
smaller rows are identities under exact coverage. -/
namespace DD.LLP
open Clock Finset
variable {V I K : Type} [DecidableEq V] [DecidableEq I]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Model (J : Finset I) (G : I → Finset V) (U : Finset V)
    (k : ℕ) (single : V → I) : Prop where
  contained : ∀ i ∈ J, G i ⊆ U
  size : ∀ i ∈ J, (G i).card ≤ k
  atom : ∀ v ∈ U, single v ∈ J ∧ G (single v) = {v}

structure Approx (J : Finset I) (G : I → Finset V) (x : I → K) (U : Finset V)
    (k : ℕ) (ε : K) : Prop where
  nonneg : ∀ i ∈ J, 0 ≤ x i
  lower : ∀ v ∈ U, 1 - ε ≤ mu J G x {v}
  upper : ∀ v ∈ U, mu J G x {v} ≤ 1 + ε
  large : ∀ B ⊆ U, 3 ≤ B.card → B.card ≤ k → 2 - ε ≤ mu J G x B + sigma J G x B

def repair (J : Finset I) (G : I → Finset V) (U : Finset V) (single : V → I)
    (x : I → K) (ε : K) (i : I) :=
  (1-5*ε)*x i + ∑ v ∈ U, if i = single v then 1-(1-5*ε)*mu J G x {v} else 0

variable {J : Finset I} {U : Finset V} {k : ℕ} {G : I → Finset V}
    {x : I → K} {single : V → I} {ε : K}

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Each charged row is evaluated on the same corrected vector. -/
theorem dot_repair (m : Model J G U k single) (a : I → K) :
    (∑ i ∈ J, a i * repair J G U single x ε i) =
      (1-5*ε)*(∑ i ∈ J, a i * x i) +
      ∑ v ∈ U, a (single v) * (1-(1-5*ε)*mu J G x {v}) := by
  simp only [repair,mul_add,mul_sum,sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun _ _ => mul_left_comm .. 
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',ite_eq_left (m.atom v hv).1]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem mu_repair (m : Model J G U k single) {A : Finset V} (sub : A ⊆ U) :
    mu J G (repair J G U single x ε) A =
     (1-5*ε)*mu J G x A + ∑ v ∈ A, (1-(1-5*ε)*mu J G x {v}) := by
  let a : I → K := fun i => if Disjoint A (G i) then 0 else 1
  have qm (y : I → K) : mu J G y A = ∑ i ∈ J, a i * y i := by
    refine sum_congr rfl fun i _ => ?_
    unfold a
    split <;> simp
  rw [qm,dot_repair m,←qm]
  congr 1
  have e : U.filter (fun v => v ∈ A) = A := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  conv => rhs; lhs; rw [← e]
  rw [sum_filter]
  refine sum_congr rfl fun i hi => ?_
  by_cases h : i ∈ A <;> simp [a,(m.atom _ hi).2,h]

omit [DecidableEq I] in
theorem entries (r : Approx J G x U k ε) (he : 0 ≤ ε) (e5 : 5*ε ≤ 1)
    {v : V} (hv : v ∈ U) :
    4*ε ≤ 1-(1-5*ε)*mu J G x {v} ∧ 1-(1-5*ε)*mu J G x {v} ≤ 6*ε := by
  have a := mul_le_mul_of_nonneg_left (r.upper v hv) (sub_nonneg.mpr e5)
  have b := mul_le_mul_of_nonneg_left (r.lower v hv) (sub_nonneg.mpr e5)
  constructor <;> nlinarith

theorem sigma_repair_lower (r : Approx J G x U k ε) (he : 0 ≤ ε) (e5 : 5*ε ≤ 1)
    (single : V → I) (A : Finset V) :
    (1-5*ε)*sigma J G x A ≤ sigma J G (repair J G U single x ε) A := by
  rw [sigma,sigma,mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · unfold repair
    apply le_add_of_nonneg_right
    refine sum_nonneg fun v hv => ?_
    split
    · exact (show 0 ≤ 4*ε by positivity).trans (entries r he e5 hv).1
    · exact le_rfl
  · simp

omit [DecidableEq I] [LinearOrder K] [IsStrictOrderedRing K] in
theorem one_two (y : I → K) (cover : ∀ v ∈ U, mu J G y {v} = 1)
    {A : Finset V} (sub : A ⊆ U) (ne : A.Nonempty) (sm : A.card ≤ 2) :
    mu J G y A + sigma J G y A = 2 := by
  obtain ⟨i,hi⟩ := ne
  have h : ∃ j ∈ A, A = {i,j} := by
    by_cases hn : (A.erase i).Nonempty
    · obtain ⟨j,hj⟩ := hn
      have card : (A.erase i).card ≤ 1 := by rw [card_erase_of_mem hi];omega
      have eq : A.erase i = {j} := by
        ext v
        rw [mem_singleton]
        exact ⟨fun h => card_le_one.mp card v h j hj,fun e => e ▸ hj⟩
      exact ⟨j,mem_of_mem_erase hj,by rw [← eq, insert_erase hi]⟩
    · have e := not_nonempty_iff_eq_empty.mp hn
      exact ⟨i,hi,by simpa [e] using (insert_erase hi).symm⟩
  obtain ⟨j,hj,rfl⟩ := h
  have e : mu J G y {i,j} + sigma J G y {i,j} = mu J G y {i}+mu J G y {j} := by
    unfold mu sigma
    rw [←sum_add_distrib,←sum_add_distrib]
    exact sum_congr rfl fun w _ => by
      by_cases l : i ∈ G w <;> by_cases h : j ∈ G w <;>
        simp [disjoint_insert_left,insert_subset_iff,l,h]
  rw [e,cover i (sub hi),cover j (sub hj)]
  norm_num

theorem repair_valid (m : Model J G U k single) (r : Approx J G x U k ε)
    (he : 0 ≤ ε) (e5 : 5*ε ≤ 1) : Valid J G (repair J G U single x ε) U k := by
  have cover (v) (hv : v ∈ U) : mu J G (repair J G U single x ε) {v} = 1 := by
    rw [mu_repair m (singleton_subset_iff.mpr hv),sum_singleton]
    ring
  refine ⟨⟨?_,cover⟩,m.contained,m.size,?_⟩
  · intro i hi
    apply add_nonneg (mul_nonneg (sub_nonneg.mpr e5) (r.nonneg i hi))
    refine sum_nonneg fun v hv => ?_
    split
    · exact le_trans (by positivity) (entries r he e5 hv).1
    · exact le_rfl
  intro A h ne rank
  by_cases small : A.card ≤ 2
  · exact (one_two _ cover h ne small).ge
  rw [mu_repair m h]
  have big : 3 ≤ A.card := by omega
  have bound : 12*ε ≤ ∑ v ∈ A, (1-(1-5*ε)*mu J G x {v}) := by
    calc
      _ ≤ ∑ _v ∈ A, 4*ε := by
        rw [sum_const,nsmul_eq_mul]
        have ge : (3:K) ≤ A.card := by exact_mod_cast big
        nlinarith
      _ ≤ _ := sum_le_sum fun _ hv => (entries r he e5 (h hv)).1
  have row := mul_le_mul_of_nonneg_left (r.large _ h big rank) (sub_nonneg.mpr e5)
  nlinarith [sigma_repair_lower r he e5 single A]

theorem repair_cost (m : Model J G U k single) (r : Approx J G x U k ε)
    (he : 0 ≤ ε) (e5 : 5*ε ≤ 1) (c : I → K) (hc : ∀ i ∈ J, 0 ≤ c i) :
    (∑ i ∈ J, c i * repair J G U single x ε i) ≤
     (∑ i ∈ J, c i * x i) + 6*ε * ∑ v ∈ U, c (single v) := by
  rw [dot_repair m, mul_sum U]
  refine add_le_add ?_ (sum_le_sum fun v hv => ?_)
  · have h : 0 ≤ ∑ i ∈ J, c i * x i :=
      sum_nonneg fun i hi => mul_nonneg (hc _ hi) (r.nonneg _ hi)
    nlinarith
  · rw [mul_comm (6*ε)]
    exact mul_le_mul_of_nonneg_left (entries r he e5 hv).2 (hc _ (m.atom v hv).1)
end DD.LLP
