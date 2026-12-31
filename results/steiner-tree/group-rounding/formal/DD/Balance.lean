import DD.Change
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

namespace DD.Clock
open Finset
variable {V I K : Type} [DecidableEq V]
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {J : Finset I} {G : I → Finset V} {x : I → K} {U : Finset V}

structure Cover (J : Finset I) (G : I → Finset V) (x : I → K) (U : Finset V) : Prop where
  nonneg : ∀ i ∈ J, 0 ≤ x i
  full : ∀ u ∈ U, mu J G x {u} = 1

structure Valid (J : Finset I) (G : I → Finset V) (x : I → K) (U : Finset V)
    (k : ℕ) : Prop extends Cover J G x U where
  inU : ∀ i ∈ J, G i ⊆ U
  rank : ∀ i ∈ J, (G i).card ≤ k
  rows : ∀ B ⊆ U, B.Nonempty → B.card ≤ k → 2 ≤ mu J G x B + sigma J G x B

theorem Cover.mono (h : Cover J G x U) {A B : Finset V} (ab : A ⊆ B) :
    mu J G x A ≤ mu J G x B := by
  refine sum_le_sum (fun i hi => ?_)
  split
  · split
    · exact le_rfl
    · exact h.nonneg i hi
  · next hn => rw [ite_eq_right (fun hd => hn (Disjoint.mono_left ab hd))]

theorem Cover.lower (h : Cover J G x U) {S : Finset V}
    (sub : S ⊆ U) (pos : S.Nonempty) : 1 ≤ mu J G x S := by
  obtain ⟨u,hu⟩ := pos
  exact le_trans (le_of_eq (h.full u (sub hu)).symm) (h.mono (singleton_subset_iff.mpr hu))

theorem Cover.live (h : Cover J G x U) {S : Finset V}
    (sub : S ⊆ U) (pos : S.Nonempty) :
    ∃ i ∈ J, 0 < x i ∧ ¬ Disjoint S (G i) := by
  by_contra! hyp
  have le : mu J G x S ≤ 0 := by
    unfold mu
    refine sum_nonpos (fun i hi => ?_)
    by_cases hx : 0 < x i
    · rw [ite_eq_left (hyp i hi hx)]
    · split
      · exact le_rfl
      · exact le_of_not_gt hx
  exact (not_lt_of_ge ((h.lower sub pos).trans le)) zero_lt_one

def potential (J : Finset I) (G : I → Finset V) (x : I → K)
    (c : I → Finset V → K) (S : Finset V) : K :=
  ∑ j ∈ J, x j * value J G x (c j) (S ∩ G j)

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] theorem potential_empty (c : I → Finset V → K) : potential J G x c ∅ = 0 := by
  simp [potential]

variable {c : I → Finset V → K}

theorem global_drift (h : Cover J G x U) (z : ∀ i ∈ J, c i ∅ = 0)
    {S : Finset V} (sub : S ⊆ U) :
    ∑ i ∈ J, x i * (potential J G x c S - potential J G x c (S \ G i)) =
      ∑ i ∈ J, x i * c i (S ∩ G i) := by
  simp only [potential, ← sum_sub_distrib, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have aux : ∀ B ⊆ S ∩ G j, B.Nonempty → mu J G x B ≠ 0 :=
    fun _ hb hn => ne_of_gt (zero_lt_one.trans_le (h.lower (Subset.trans hb
      (Subset.trans inter_subset_left sub)) hn))
  rw [← drift J G x (c j) (z j hj) _ aux, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have eq : (S \ G i) ∩ G j = (S ∩ G j) \ G i := by
    ext; simp only [mem_sdiff,mem_inter]; tauto
  rw [eq]
  ring

/-- A nonempty residual admits a purchase certifiable from current data.
It drops at least one terminal. This uses no independence of leaf states. -/
theorem affordable (h : Cover J G x U) (z : ∀ i ∈ J, c i ∅ = 0)
    {S : Finset V} (sub : S ⊆ U) (ne : S.Nonempty) :
    ∃ i ∈ J, 0 < x i ∧ ¬ Disjoint S (G i) ∧
      c i (S ∩ G i) + potential J G x c (S \ G i) ≤ potential J G x c S := by
  let f := fun i => x i * c i (S ∩ G i) -
    x i * (potential J G x c S - potential J G x c (S \ G i))
  have he : ∑ i ∈ J, f i = 0 := by
    unfold f
    rw [sum_sub_distrib,global_drift h z sub,sub_self]
  by_contra! hyp
  have good : ∀ i ∈ J, 0 < x i → ¬ Disjoint S (G i) → 0 < f i := by
    intro i hi hx ht
    dsimp only [f]
    rw [← mul_sub]
    exact mul_pos hx (by linarith [hyp i hi hx ht])
  have all : ∀ i ∈ J, 0 ≤ f i := by
    intro i hi
    rcases (h.nonneg i hi).eq_or_lt with eq|hx
    · simp [f,← eq]
    by_cases hd : Disjoint S (G i)
    · have a : S \ G i = S := sdiff_eq_self_of_disjoint hd
      simp [f, a,disjoint_iff_inter_eq_empty.mp hd,z i hi]
    exact (good i hi hx hd).le
  obtain ⟨i,hi,hx,ht⟩ := h.live sub ne
  exact he.not_gt (sum_pos' all ⟨i,hi,good i hi hx ht⟩)
end DD.Clock
