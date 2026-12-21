import Word3.ProbeRows

/-!
Count-only and expansion share their two directories. The query scan
reads the group length at a hit. Expansion also visits every ticket.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Probe
open Orbit Finset Radix
open scoped Classical

variable {α F D U K Y M : Type} {p d : ℕ} [Fact p.Prime]
    [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y]
    (L : Lanes α (Direct p d) F D Y) (A : Adapter F D U K)
    (τ : Origin d) (g : Name p d)
    (r : Codec (Direct p d × K)) (l : Codec (Entry (Direct p d) F D Y))

def scan [AddCommMonoid M] (f : Query α g → M) : M :=
  let tree := (directory r L.right (offerKey L A)).tree
  ((requests L g).toList.map fun a =>
    ((fetch tree (r.value (askKey L A τ g a))).items.map fun b => f (a,b)).sum).sum

variable [Fintype U]

def countOnly : ℕ :=
  let tree := (directory l (tickets L g) (storedKey L A g)).tree
  scan L A τ g r fun q => (fetch tree (l.value (known L A τ g q))).count

def expand [AddCommMonoid M] (f : Returned α U g → M) : M :=
  let tree := (directory l (tickets L g) (storedKey L A g)).tree
  scan L A τ g r fun q =>
    ((fetch tree (l.value (known L A τ g q))).items.map fun a => f (q,a)).sum

variable [DecidableEq α] [DecidableEq K] [DecidableEq U]
  [DecidableEq F] [DecidableEq D] [DecidableEq Y]

omit [Fintype U] [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y]
    [DecidableEq U] [DecidableEq F] [DecidableEq D] [DecidableEq Y] in
theorem scan_eq [AddCommMonoid M] (f : Query α g → M) :
    scan L A τ g r f = ∑ q ∈ hits L A τ g, f q := by
  unfold scan
  dsimp only
  rw [←List.sum_toFinset _ (nodup_toList _),toList_toFinset,
    hits,sum_filter,sum_product]
  apply sum_congr rfl
  intro a _
  change ((search r L.right (offerKey L A) (askKey L A τ g a)).items.map _).sum = _
  rw [←List.sum_toFinset _ (search_nodup r L.right (offerKey L A) _),
    search_set,sum_filter]

theorem expand_eq [AddCommMonoid M] (f : Returned α U g → M) :
    expand L A τ g r l f = ∑ h ∈ returns L A τ g, f h := by
  unfold expand
  dsimp only
  rw [scan_eq,returns,sum_filter,sum_product]
  apply sum_congr rfl
  intro q _
  change ((search l (tickets L g) (storedKey L A g) (known L A τ g q)).items.map _).sum = _
  rw [←List.sum_toFinset _ (search_nodup l (tickets L g) (storedKey L A g) _),
    search_set,sum_filter]

omit [DecidableEq U] in
theorem count_eq :
    countOnly L A τ g r l = (returns L A τ g).card := by
  unfold countOnly
  dsimp only
  rw [scan_eq,returns,card_filter,sum_product]
  apply sum_congr rfl
  intro q _
  change (search l (tickets L g) (storedKey L A g) (known L A τ g q)).count = _
  rw [search_count,card_filter]

end Word3.Probe
