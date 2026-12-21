import Word3.RightOffer
import Word3.SourceGroup

/-! For each site, retain the first position per key. The others can
be loaded at their ordinary addresses with coefficient zero. -/
noncomputable section
set_option autoImplicit false
namespace Word3.Panel
open Orbit Probe Finset Grouped
open scoped Classical

variable {p d j l : ℕ} [Fact p.Prime] {α F D Y : Type}

theorem primary_sum (v : Fin l → ℤ) {S : Finset ℤ} (hS : S ⊆ keys v) (f : ℤ → ℤ) :
    (∑ i, if Source.position v (v i) = (i.val:ℤ)+1 ∧ v i ∈ S then f (v i) else 0)
      = ∑ z ∈ S, f z := by
  rw [← sum_filter]
  refine sum_bij (fun i _ => v i) (fun i h => (mem_filter.mp h).2.2) ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj e
    have hi' := (mem_filter.mp hi).2.1
    have hj' := (mem_filter.mp hj).2.1
    rw [e] at hi'
    exact Fin.ext (by omega)
  · intro a ha
    obtain ⟨i,hi,hv⟩ := rep_ok (hS ha)
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,by simp [hv,Source.position,hi,ha]⟩,hv⟩

variable [DecidableEq F] [DecidableEq D] [DecidableEq Y]

theorem one_right (hp : 4 < p) (e : Direct p d) (τ : Origin d) (hj : j ≤ ell p d)
    (s : Binary (ell p d-j)) (u : Binary j)
    (a : Finset α) (x : α → Entry (Direct p d) F D Y) (w : α → ℤ)
    (f : F) (b : D) (y : Y) :
    rightTable a x w e τ hj s u f b y =
    ∑ i ∈ a, if sent e τ hj s (x i).1.1 ∧ top e hj (x i).1.1 = u ∧
        (x i).1.2 = f ∧ (x i).2.1 = b ∧ (x i).2.2 = y then w i else 0 := by
  have h := collect hp e τ hj s id u a x w f b y
  rw [show (∑ v, if id v = u then rightTable a x w e τ hj s v f b y else 0) =
    rightTable a x w e τ hj s u f b y by simp] at h
  refine h.trans (sum_congr rfl fun i _ => ?_)
  apply if_congr _ rfl rfl
  simp only [id_eq];tauto

end Word3.Panel
