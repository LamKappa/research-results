import DD.Comparison
import DD.Correlation

namespace DD.Clock
open Finset
noncomputable section
variable {V ι : Type} [DecidableEq V] {J : Finset ι} {G : ι → Finset V}
    {x : ι → ℝ} {A : Finset V} {f g : Finset V → ℝ}

theorem value_add : value J G x (fun B => f B + g B) A = value J G x f A + value J G x g A :=
  by simp only [value,coeff,mul_add,sum_add_distrib,add_div]

theorem value_sub : value J G x (fun B => f B - g B) A = value J G x f A - value J G x g A :=
  by simp only [value,coeff,mul_sub,sum_sub_distrib,sub_div]

theorem value_scale (c : ℝ) :
    value J G x (fun B => c*f B) A = c * value J G x f A := by
  unfold value coeff
  rw [mul_sum]
  refine sum_congr rfl fun _ _ => ?_
  rw [←mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem value_congr (eq : ∀ B ⊆ A, f B = g B) :
    value J G x f A = value J G x g A := by
  unfold value coeff
  refine sum_congr rfl fun j hj => ?_
  congr 1
  exact sum_congr rfl fun i hi => by rw [eq i ((mem_powerset.mp hi).trans (mem_powerset.mp hj))]

theorem value_linear (h : Cover J G x A) {B : Finset V}
    (sub : B ⊆ A) (ne : B.Nonempty) :
    value J G x (unmarked B) A = 1 / mu J G x B := by
  have z : unmarked B ∅ = 0 := ite_eq_right fun h => ne.ne_empty (subset_empty.mp h)
  have a := integration h (Subset.refl A) z
  have b := tail_decay (zero_lt_one.trans_le (h.lower sub ne)) 0
  rw [decay_start] at b
  have eq (t : ℝ) : avg J G x t A (unmarked B) = decay (mu J G x B) t := by
    rw [survival,ite_eq_left sub]
  exact le_antisymm (a.le b fun t _ => (eq t).le) (b.le a fun t _ => (eq t).ge)

theorem value_single (h : Cover J G x A) {u : V} (hu : u ∈ A) :
    value J G x (missed u) A = 1 := by
  have e : missed u = unmarked {u} := by funext; simp [unmarked,missed]
  rw [e,value_linear h (singleton_subset_iff.mpr hu) (singleton_nonempty _), h.full _ hu,div_one]

theorem value_pair (h : Cover J G x A) {u v : V} (hu : u ∈ A) (hv : v ∈ A) :
    value J G x (fun S => missed u S * missed v S) A = 1 / mu J G x {u,v} := by
  have e : (fun S => missed u S * missed v S) = unmarked {u,v} := by
    funext S;by_cases a : u ∈ S <;> by_cases b : v ∈ S <;>
      simp [unmarked,missed,a,b,insert_subset_iff]
  rw [e,value_linear h (by simp [insert_subset_iff,hu,hv]) (insert_nonempty ..)]

theorem univ_mono (h : Cover J G x A) (le : ∀ B ⊆ A, f B ≤ g B)
    (f0 : f ∅ = 0) (g0 : g ∅ = 0) :
    value J G x f A ≤ value J G x g A := value_mono h (Subset.refl _) f0 g0 le

theorem value_nn (h : Cover J G x A) (le : ∀ B ⊆ A, 0 ≤ f B) (f0 : f ∅ = 0) :
    0 ≤ value J G x f A := by
  have e : value J G x (fun _ => (0:ℝ)) A = 0 := by simp [value,coeff]
  rw [← e]; exact univ_mono h le rfl f0
end
end DD.Clock
