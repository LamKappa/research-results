import DD.Survival
namespace DD.Clock
open Finset
variable {V I : Type} [DecidableEq V]
variable {J : Finset I} {G : I → Finset V} {x : I → ℝ} {t : ℝ}
    {A B : Finset V} {f g : Finset V → ℝ}

theorem avg_sub : avg J G x t A (fun B => f B - g B) =
    avg J G x t A f - avg J G x t A g := by
  simp only [avg,coeff,mul_sub,sum_sub_distrib,sub_mul]

theorem avg_neg : avg J G x t A (fun B => -f B) = -avg J G x t A f := by
  simp only [avg,coeff,mul_neg,neg_mul,Finset.sum_neg_distrib]

theorem avg_zero : avg J G x t A (fun _ => 0) = 0 := avg_const _

theorem avg_congr (eq : ∀ B ⊆ A, f B = g B) :
    avg J G x t A f = avg J G x t A g := by
  unfold avg coeff
  refine sum_congr rfl fun B hb => ?_
  congr 1
  exact sum_congr rfl fun S hs => by rw [eq S ((mem_powerset.mp hs).trans (mem_powerset.mp hb))]

theorem avg_nonneg (hx : ∀ i ∈ J, 0 ≤ x i) (ht : 0 ≤ t)
    (h : ∀ B ⊆ A, 0 ≤ f B) : 0 ≤ avg J G x t A f :=
  le_trans (le_of_eq (avg_const 0).symm) (avg_mono hx ht h)

theorem initial_mono (hx : ∀ i ∈ J, 0 ≤ x i) (ht : 0 ≤ t)
    (hf : Monotone f) (le : B ⊆ A) : avg J G x t B f ≤ avg J G x t A f := by
  classical
  induction J using Finset.induction_on generalizing A B with
  | empty => simpa using hf le
  | @insert i J hi ih =>
    have a : ∀ j ∈ J, 0 ≤ x j := fun j hj => hx j (mem_insert_of_mem hj)
    rw [avg_insert hi,avg_insert hi]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih a le) (decay_pos ..).le)
      (mul_le_mul_of_nonneg_left (ih a (sdiff_subset_sdiff le (Subset.refl _)))
        (sub_nonneg.mpr (decay_le (hx i (mem_insert_self ..)) ht)))

theorem assoc_two {p a b c d : ℝ} (hp : 0 ≤ p) (h : p ≤ 1)
    (hac : c ≤ a) (hbd : d ≤ b) :
    (p*a + (1-p)*c) * (p*b + (1-p)*d) ≤ p*(a*b) + (1-p)*(c*d) := by
  have m := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr h))
    (mul_nonneg (sub_nonneg.mpr hac) (sub_nonneg.mpr hbd))
  linarith

/-- Positive association for any number of leaves sharing the same clocks. -/
theorem associated (hx : ∀ i ∈ J, 0 ≤ x i) (ht : 0 ≤ t)
    (hf : Monotone f) (hg : Monotone g) :
    avg J G x t A f * avg J G x t A g ≤ avg J G x t A (fun C => f C * g C) := by
  classical
  induction J using Finset.induction_on generalizing A with
  | empty => simp
  | @insert i J hi ih =>
    have a : ∀ j ∈ J, 0 ≤ x j := fun j hj => hx j (mem_insert_of_mem hj)
    have q := decay_le (hx i (mem_insert_self ..)) ht
    simp only [avg_insert hi]
    exact (assoc_two (decay_pos ..).le q (initial_mono a ht hf sdiff_subset)
        (initial_mono a ht hg sdiff_subset)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (ih a) (decay_pos ..).le)
        (mul_le_mul_of_nonneg_left (ih a) (sub_nonneg.mpr q)))

theorem associated_down (hx : ∀ i ∈ J, 0 ≤ x i) (ht : 0 ≤ t)
    (hf : Antitone f) (hg : Antitone g) :
    avg J G x t A f * avg J G x t A g ≤ avg J G x t A (fun C => f C * g C) := by
  have mf : Monotone (fun S => -f S) := fun _ _ h => neg_le_neg (hf h)
  have mg : Monotone (fun S => -g S) := fun _ _ h => neg_le_neg (hg h)
  simpa only [avg_neg,neg_mul_neg] using associated (G:=G) (A:=A) hx ht mf mg

/-- Conditioning on a whole set still being unmarked leaves exactly the
subfamily of clocks missing it. No posterior independence of leaves. -/
theorem condition (J : Finset I) (G : I → Finset V) (x : I → ℝ)
    (t : ℝ) (A B : Finset V) (f : Finset V → ℝ) :
    avg J G x t A (fun S => unmarked B S * f S) =
      if B ⊆ A then decay (mu J G x B) t *
        avg (J.filter (fun i => Disjoint B (G i))) G x t A f else 0 := by
  classical
  induction J using Finset.induction_on generalizing A with
  | empty => by_cases h : B ⊆ A <;> simp [h,unmarked,mu]
  | @insert i J hi ih =>
    rw [avg_insert hi,ih,ih,filter_insert]
    have e : B ⊆ A \ G i ↔ B ⊆ A ∧ Disjoint B (G i) := by
      rw [Finset.disjoint_left]
      constructor
      · intro h
        exact ⟨fun a ha => (mem_sdiff.mp (h ha)).1,fun _ ha => (mem_sdiff.mp (h ha)).2⟩
      · rintro ⟨s,d⟩ a ha
        exact mem_sdiff.mpr ⟨s ha,d ha⟩
    by_cases hs : B ⊆ A
    · by_cases hd : Disjoint B (G i)
      · have ni : i ∉ J.filter (fun j => Disjoint B (G j)) := by simp [hi]
        simp only [e,hs,hd,ite_true,true_and,avg_insert ni,mu,sum_insert hi,zero_add]
        ring
      · simp [e,hs,hd,mu,sum_insert hi,decay_add,mul_assoc]
    · simp [e,hs]
end DD.Clock
