import RP.SF167.StableExchange
import RP.SF167.High
/-! Semantic interface for the unrooted separation problem. Exhaustive
separation exists on the finite menu. Efficiency of a particular banded
implementation is a separate claim. -/
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {b' : V → ℚ} {t Y : ℚ} {N : Finset E}


theorem owned_joins (hu : U ∈ g.parts F) : g.joins (g.partEdges F F U) U := by
  intro x hx y hy
  apply g.walk_iff_cut.mpr
  intro l hl
  let k v := if v ∈ U then l v else 0
  have hc : g.closed F k := by
    intro i hi
    have hiff := tagged.mp (g.const_part hu i hi)
    by_cases h : (g.ends i).1 ∈ U
    · have he := hl i (mem_filter.mpr ⟨hi,((g.eq_of_in_part hu _).mp h).symm⟩)
      simp [k,h,hiff.mp h,he]
    · simp [k,h,mt hiff.mpr h]
  simpa [k,hx,hy] using g.walk_const (g.same_part hu hx hy) hc

def Gain (N : Finset E) (b' : V → ℚ) (C : Finset E) (S : Finset V) :=
  C ⊆ N ∧ g.joins C S ∧ (∀ v ∈ S, 0 < b' v) ∧ g.bill C + peak b' S < ∑ v ∈ S, b' v

instance gainDec (N : Finset E) (b : V → ℚ) (C : Finset E) (S : Finset V) :
    Decidable (g.Gain N b C S) := by unfold Gain joins;infer_instance

def Settled (N : Finset E) (b' : V → ℚ) :=
  ∀ C ⊆ N, ∀ S, g.joins C S → (1 - 4*Δ)*(∑ v ∈ S, b' v) ≤ g.bill C + peak b' S

def Separation (N : Finset E) (b' : V → ℚ) (result : Option (Finset E × Finset V)) :=
  match result with
  | none => g.Settled N b'
  | some (C,S) => g.Gain N b' C S

structure Scanner (N : Finset E) where
  run : (V → ℚ) → Option (Finset E × Finset V)
  valid : ∀ b', (∀ v, 0 ≤ b' v) → g.Separation N b' (run b')

omit [DecidableEq V] [Fintype V] in
theorem settle_missing (hn : ∀ C S, ¬ g.Gain N b' C S) (hb : ∀ v, 0 ≤ b' v) :
    g.Settled N b' := by
  intro C hc S hs
  let T := Split.live S b'
  have ht : T ⊆ S := Split.live_sub _ _
  have he : (∑ v ∈ S, b' v) = ∑ v ∈ T, b' v := Split.sum_surviving (fun v _ => hb v)
  have hw : (∑ v ∈ T, b' v) ≤ g.bill C + peak b' T := by
    by_contra! h
    exact hn C T ⟨hc,fun _ h1 _ h2 => hs _ (ht h1) _ (ht h2),
      fun _ h => (mem_filter.mp h).2,h⟩
  have hm : peak b' T ≤ peak b' S :=
    peak_le (peak_nn _ _) (fun x hx => le_peak _ (ht hx))
  have hh : 0 ≤ ∑ v ∈ S, b' v := sum_nonneg (fun _ _ => hb _)
  unfold Δ
  linarith only [hh,hw,he,hm]

/-- A scanner from explicit finite powersets. No running time claim. -/
def exhaustive (N : Finset E) : g.Scanner N where
  run b' :=
    let X := (N.powerset ×ˢ (univ : Finset V).powerset).filter fun a => g.Gain N b' a.1 a.2
    X.toList.head?
  valid b' hb := by
    let X := (N.powerset ×ˢ (univ : Finset V).powerset).filter fun a => g.Gain N b' a.1 a.2
    change g.Separation N b' X.toList.head?
    cases he : X.toList.head? with
    | none =>
      apply g.settle_missing _ hb
      intro C S h
      have hx : (C,S) ∈ X := mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_powerset.mpr h.1,mem_powerset.mpr (subset_univ _)⟩,h⟩
      have hh := List.head?_eq_none_iff.mp he
      have h' := mem_toList.mpr hx
      rw [hh] at h'
      simp at h'
    | some a =>
      have hx := mem_toList.mp (List.mem_of_mem_head? (show a ∈ X.toList.head? by simp [he]))
      exact (mem_filter.mp hx).2

theorem no_quote (h : g.Settled N b') (hf : F ⊆ N) (hbp : ∀ v, b' v ≤ p v) :
    (1-4*Δ) * (∑ v, b' v) ≤ g.score F p := by
  have step (U : Finset V) (hu : U ∈ g.parts F) :
      (1-4*Δ)*(∑ v ∈ U, b' v) ≤ g.bill (g.partEdges F F U) + peak p U := by
    refine (h _ ((g.owned_sub _ _ _).trans hf) _ (g.owned_joins hu)).trans
      (add_le_add le_rfl ?_)
    exact peak_le (peak_nn _ _) (fun _ hx => (hbp _).trans (le_peak _ hx))
  have hh := sum_le_sum step
  rw [← mul_sum,sum_add_distrib,g.sum_all_parts,g.owned_bill] at hh
  exact hh

end
end R67.Net
