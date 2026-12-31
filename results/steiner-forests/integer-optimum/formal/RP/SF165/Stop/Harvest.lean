import RP.SF165.Stop.LeafWin
import RP.SF165.Stop.Restore
import RP.SF165.Stop.Tail

/-! Simultaneously cut every designated positive leaf and every
advantageous true-price deletion, before suppressing zero leaves. -/

namespace R65.Stop.Cut
noncomputable section
open Finset R67.Split R67.Net
open scoped Classical

variable {V I : Type} [DecidableEq V] [DecidableEq I]
    {s : I → Finset V} {E R T H K : Finset I}
    {A B X Y : Finset V} {x y z r v : V} {e i j : I}
    {p q d : V → ℚ} {w c : I → ℚ} {b t u : ℚ}

namespace Scan
variable {a : Scan V I} {n m : ℕ}

variable {f : Preference V}
variable {j₀ : V}

def selected (a : Scan V I) (f : Preference V) (j : V) (X : Finset V) :=
  (a.tails j \ X).filter fun u => 0 < a.lastLeaf f u

def retainedNames (a : Scan V I) (f : Preference V) (j : V) (X : Finset V) :=
  insert a.root (insert j X ∪ a.selected f j X)

def noLoss (a : Scan V I) (w : I → ℚ) :=
  ∃ K, Cheap a.side a.edges a.names a.p w a.w K

omit [DecidableEq I] in
theorem tail_iff : x ∈ a.tails j₀ ↔ x ≠ j₀ ∧ x ≠ a.root ∧ x ∈ a.support := by
  simp [tails]

theorem retained_sub (hr : a.root ∈ a.support) (hj : j₀ ∈ a.support.erase a.root)
    (hx : X ⊆ a.tails j₀) (f : Preference V) : a.retainedNames f j₀ X ⊆ a.support := by
  have ht : a.tails j₀ ⊆ a.support := fun _ h => (tail_iff.mp h).2.2
  exact insert_subset hr (union_subset
    (insert_subset (mem_erase.mp hj).2 (hx.trans ht))
    ((filter_subset _ _).trans (sdiff_subset.trans ht)))

theorem retained_mass (a : Scan V I) (f : Preference V) (j : V)
    (hx : X ⊆ a.tails j) (hj : j ≠ a.root) :
    (∑ v ∈ a.retainedNames f j X, a.p v) =
      a.p a.root + a.p j + (∑ v ∈ X, a.p v) + ∑ v ∈ a.selected f j X, a.p v := by
  have he : a.selected f j X ⊆ a.tails j \ X := filter_subset _ _
  have hr : a.root ∉ insert j X ∪ a.selected f j X := by
    intro h
    rcases mem_union.mp h with h'|h'
    · rcases mem_insert.mp h' with eq|hX
      · exact hj eq.symm
      exact (tail_iff.mp (hx hX)).2.1 rfl
    exact (tail_iff.mp (mem_sdiff.mp (he h')).1).2.1 rfl
  have hd : Disjoint (insert j X) (a.selected f j X) := by
    apply disjoint_left.mpr
    intro u hu hv
    obtain ⟨ht,hn⟩ := mem_sdiff.mp (he hv)
    exact (mem_insert.mp hu).elim (tail_iff.mp ht).1 hn
  have hn : j ∉ X := fun hh => (tail_iff.mp (hx hh)).1 rfl
  rw [retainedNames,sum_insert hr,sum_union hd,sum_insert hn]
  ring

omit [DecidableEq I] in
theorem support_mass (a : Scan V I) (j : V) (hr : a.root ∈ a.support)
    (hj : j ∈ a.support.erase a.root) :
    (∑ v ∈ a.support, a.p v) =
      a.p a.root + a.p j + ∑ v ∈ a.tails j, a.p v := by
  unfold tails
  linarith only [add_sum_erase _ a.p hr,add_sum_erase _ a.p hj]

theorem selected_credit (a : Scan V I) (f : Preference V) (j : V) (X : Finset V) :
    (∑ v ∈ a.selected f j X, a.lastLeaf f v) =
      ∑ v ∈ a.tails j \ X, a.lastLeaf f v := by
  apply sum_subset (filter_subset _ _)
  intro v hv hn
  exact le_antisymm (not_lt.mp (fun h => hn (mem_filter.mpr ⟨hv,h⟩))) (Mesh.last_nn ..)

theorem gather (h : a.Sound) (hf : f.ordered a.p a.names)
    (hr : f.best a.names a.root) (hd : a.noLoss w) (j : V) (X : Finset V) :
    ∃ T ⊆ a.edges, (∀ v ∈ a.retainedNames f j X, v ∉ insert j X → a.Holds f T v) ∧
      loss w a.w a.edges +
      (∑ v ∈ a.selected f j X, (a.lastLeaf f v - a.p v)) ≤
      gain a.side a.names a.p w T := by
  let B := a.selected f j X
  obtain ⟨K,hk⟩ := hd
  have hb (v) (hv : v ∈ B) := harvest_one h hf hr
    (tail_iff.mp (mem_sdiff.mp (mem_filter.mp hv).1).1).2.1 (mem_filter.mp hv).2
  choose! R hh using hb
  let U := B.biUnion R
  have hR (v) (hv : v ∈ B) := (hh v hv).1
  have hu : U ⊆ a.edges := biUnion_subset.mpr hR
  refine ⟨U ∪ K,union_subset hu hk.sub,?_,?_⟩
  · intro v hv hn
    rcases mem_insert.mp hv with rfl|h₁
    · exact fun _ hy _ => hr.2 _ hy
    have hm := (mem_union.mp h₁).resolve_left hn
    exact (hh v hm).2.1.more ((subset_biUnion_of_mem R hm).trans subset_union_left)
  refine le_trans ?_ (hk.union h.nested hu)
  apply add_le_add le_rfl
  exact (sum_le_sum fun _ hv => (hh _ hv).2.2).trans (h.original.aggregate h.nested B R hR)

end Scan

end
end R65.Stop.Cut
