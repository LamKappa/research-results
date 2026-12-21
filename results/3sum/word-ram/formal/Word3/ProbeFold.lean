import Word3.ProbeWork

/-! Stateful streaming over the two directories. Group scans are nested
folds. There is no temporary list of all hits or returned tuples. -/
noncomputable section
set_option autoImplicit false
namespace Word3.Probe
open Radix Finset
open scoped Classical

theorem fold_accumulate {α V M : Type} [AddCommMonoid M]
    (xs : List α) (step : V → α → V) (view : V → M) (fee : α → M)
    (he : ∀ z x, view (step z x) = view z + fee x) (v : V) :
    view (xs.foldl step v) = view v + (xs.map fee).sum := by
  induction xs generalizing v with
  | nil => simp
  | cons a xs ih => rw [List.foldl_cons,ih,he,List.map_cons,List.sum_cons,add_assoc]

variable {α F D U K Y V M : Type} {p d : ℕ} [Fact p.Prime]
    [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y]
    (L : Lanes α (Direct p d) F D Y) (A : Adapter F D U K)
    (τ : Origin d) (g : Name p d)
    (r : Codec (Direct p d × K)) (l : Codec (Entry (Direct p d) F D Y))
    [Fintype U]

def stream (step : V → Returned α U g → V) (v : V) : V :=
  let rightRows := (directory r L.right (offerKey L A)).tree
  let leftRows := (directory l (tickets L g) (storedKey L A g)).tree
  (requests L g).toList.foldl (fun buffer a =>
    (fetch rightRows (r.value (askKey L A τ g a))).items.foldl (fun buffer' b =>
      (fetch leftRows (l.value (known L A τ g (a,b)))).items.foldl
        (fun state ticket => step state ((a,b),ticket)) buffer') buffer) v

theorem stream_value [AddCommMonoid M] (step : V → Returned α U g → V) (view : V → M)
    (fee : Returned α U g → M) (he : ∀ z x, view (step z x) = view z + fee x) (v : V) :
    view (stream L A τ g r l step v) = view v + expand L A τ g r l fee := by
  unfold stream expand scan
  dsimp only
  apply fold_accumulate
  intro w a
  apply fold_accumulate
  intro w' b
  apply fold_accumulate
  exact fun z ticket => he z ((a,b),ticket)

variable [DecidableEq α] [DecidableEq K] [DecidableEq U]
    [DecidableEq F] [DecidableEq D] [DecidableEq Y]

theorem stream_count (n : ℕ) :
    stream L A τ g r l (fun m _ => m+1) n = n + countOnly L A τ g r l := by
  have h := stream_value L A τ g r l (fun m _ => m+1) id (fun _ => 1)
    (fun _ _ => rfl) n
  simpa only [id_eq,expand_eq,sum_const_nat (m:=1) (fun _ _ => rfl),mul_one,count_eq] using h

end Word3.Probe
