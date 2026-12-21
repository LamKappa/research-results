import Word3.Grouped
import Mathlib.Data.Fintype.Prod

/-! An independent set description of the four words for a target.
The set contains original position pairs, including repeats of a value. -/
set_option autoImplicit false
namespace Word3.Instance

def matchesAt (x : Instance) (k : Fin x.c) :=
  (Finset.univ ×ˢ Finset.univ).filter
    (fun ij : Fin x.a × Fin x.b => x.A ij.1 + x.B ij.2 = x.C k)

theorem matches_sum (x : Instance) (k : Fin x.c) (f : Fin x.a → ℤ) (g : Fin x.b → ℤ) :
    ∑ ij ∈ x.matchesAt k, f ij.1 * g ij.2 = Grouped.joined x (x.C k) f g := by
  rw [Grouped.joined_eq,matchesAt,Finset.sum_filter,Finset.sum_product]
  rfl

def Rows (x : Instance) (out : Ram.Store) :=
  ∀ k : Fin x.c,
    out (4*k.val) = ((x.matchesAt k).card : ℤ) ∧
    out (4*k.val+1) = ∑ ij ∈ x.matchesAt k, x.f ij.1 * x.g ij.2 ∧
    (out (4*k.val) = 0 ↔ ¬ ∃ i j, x.A i + x.B j = x.C k) ∧
    (out (4*k.val) = 0 → out (4*k.val+2) = 0 ∧ out (4*k.val+3) = 0) ∧
    (out (4*k.val) ≠ 0 →
      ∃ i : Fin x.a, ∃ j : Fin x.b, x.A i + x.B j = x.C k ∧
        out (4*k.val+2) = (i.val : ℤ)+1 ∧ out (4*k.val+3) = (j.val : ℤ)+1)

theorem Answers.rows {x : Instance} {out : Ram.Store} (r : x.Answers out) :
    x.Rows out := by
  intro k
  refine ⟨?_,?_,r.flag k,?_,?_⟩
  · have h := (matches_sum x k (fun _ => 1) (fun _ => 1)).trans (Grouped.position_count x k)
    simpa using (r k).1.trans h.symm
  · rw [matches_sum,Grouped.position_weight]
    exact (r k).2.1
  · intro hz
    have h := (x.empty_iff k).mpr ((r.flag k).mp hz)
    simpa only [h,ite_true] using (r k).2.2
  · intro hn
    apply r.index k
    exact Classical.byContradiction (fun no => hn ((r.flag k).mpr no))

end Word3.Instance
