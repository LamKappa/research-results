import DD.Correlation
import DD.Moments
namespace DD.Clock
open Finset DD.Price
noncomputable section
variable {V I' : Type} [DecidableEq V] {J : Finset I'} {G : I' → Finset V} {x : I' → ℝ}
    {A : Finset V} {a b c : V}

theorem intensity_bounds (h : Cover J G x A) {B : Finset V} (ne : B.Nonempty)
    (sub : B ⊆ A) : 0 ≤ sigma J G x B ∧ sigma J G x B ≤ 1 := by
  obtain ⟨v,hv⟩ := ne
  constructor
  · exact sum_nonneg fun i hi => by split; exact h.nonneg i hi; exact le_rfl
  rw [← h.full v (sub hv)]
  unfold sigma mu
  refine sum_le_sum fun i hi => ?_
  by_cases e : B ⊆ G i
  · simp [e,e hv]
  · rw [ite_eq_right e]
    split;exact le_rfl;exact h.nonneg i hi

theorem pair_bounds (h : Cover J G x A) (ha : a ∈ A) (hb : b ∈ A) :
    0 ≤ sigma J G x {a,b} ∧ sigma J G x {a,b} ≤ 1 :=
  intensity_bounds h (insert_nonempty ..) (by simp [insert_subset_iff,ha,hb])

def three (J : Finset I') (G : I' → Finset V) (x : I' → ℝ) (a b c : V) :=
  sigma J G x {a,b} + sigma J G x {a,c} + sigma J G x {b,c}

theorem triple_count (h : Cover J G x A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    three J G x a b c = 3 - mu J G x {a,b,c} + sigma J G x {a,b,c} := by
  have e : (3:ℝ) = mu J G x {a} + mu J G x {b} + mu J G x {c} := by
    rw [h.full _ ha,h.full _ hb,h.full _ hc]; norm_num
  rw [e]
  unfold three sigma mu
  simp only [←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases u : a ∈ G i <;> by_cases v : b ∈ G i <;> by_cases w : c ∈ G i <;>
    simp [insert_subset_iff,disjoint_insert_left,u,v,w]

theorem triple_mu_le (h : Cover J G x A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    mu J G x {a,b,c} ≤ 3 := by
  have e : (3:ℝ) = mu J G x {a} + mu J G x {b} + mu J G x {c} := by
    rw [h.full _ ha,h.full _ hb,h.full _ hc];norm_num
  rw [e]
  unfold mu
  simp only [←sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases u : a ∈ G i <;> by_cases v : b ∈ G i <;> by_cases w : c ∈ G i <;>
    simp [disjoint_insert_left,u,v,w] <;> linarith [h.nonneg _ hi]

theorem clear_triple (h : Cover J G x A) (ha : a ∈ A) (hb : b ∈ A)
    (hc : c ∈ A) (t : ℝ) :
    avg J G x t A (clear {a,b,c}) - q t ^ 3 =
      decay (mu J G x {a,b}) t + decay (mu J G x {a,c}) t +
      decay (mu J G x {b,c}) t - 3*decay 2 t - decay (mu J G x {a,b,c}) t +
      decay 3 t := by
  have eq : clear {a,b,c} = fun S =>
      (1:ℝ) - missed a S - missed b S - missed c S + missed a S * missed b S +
        missed a S * missed c S + missed b S * missed c S - unmarked {a,b,c} S := by
    funext S
    by_cases u : a ∈ S <;> by_cases v : b ∈ S <;> by_cases w : c ∈ S <;>
      norm_num [clear,missed,unmarked,insert_subset_iff,disjoint_insert_left,u,v,w]
  rw [eq,avg_sub,avg_add,avg_add,avg_add,avg_sub,avg_sub,avg_sub,avg_const,
    mean_miss h ha,mean_miss h hb,mean_miss h hc,
    joint_miss ha hb,joint_miss ha hc,joint_miss hb hc,survival,
    ite_eq_left (by simp [insert_subset_iff,ha,hb,hc])]
  have e2 : decay 2 t = p t^2 := by simpa using decay_nat 2 t
  have e3 : decay 3 t = p t^3 := by simpa using decay_nat 3 t
  rw [q,e2,e3]; unfold p;ring

theorem area_triple (h : Cover J G x A) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) :
    Area 0 cut (fun t => avg J G x t A (clear {a,b,c}) - q t ^ 3)
      (F (mu J G x {a,b}) + F (mu J G x {a,c}) + F (mu J G x {b,c}) -
        3*F 2 - F (mu J G x {a,b,c}) + F 3) := by
  have l {B : Finset V} (sub : B ⊆ A) (ne : B.Nonempty) := F_formula (zero_lt_one.trans_le (h.lower sub ne))
  have r (i j : V) (a : i ∈ A) (b : j ∈ A) := l (B:={i,j})
    (by simp [insert_subset_iff,a,b]) (insert_nonempty ..)
  simp_rw [clear_triple h ha hb hc]
  exact (((((r _ _ ha hb).add (r _ _ ha hc)).add (r _ _ hb hc)).sub
    ((F_formula (by norm_num : (0:ℝ) < 2)).scale 3)).sub
      (l (by simp [insert_subset_iff,ha,hb,hc]) (insert_nonempty ..))).add (F_formula (by norm_num))
end
end DD.Clock
