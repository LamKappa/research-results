import Word3.LinkCount
import Word3.ProbeEvents

/-! The actual right walk and left length reads agree with countOnly.
Both groups refer to the same keys and all duplicate tickets are retained. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe.Link
open Ram Trie Finset
open scoped Classical

variable {α F D U K Y : Type} {p d : ℕ} [Fact p.Prime]
    [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y]
    (L : Lanes α (Direct p d) F D Y) (A : Adapter F D U K)
    (τ : Origin d) (g : Name p d)
    (r : Codec (Direct p d × K)) (l : Codec (Entry (Direct p d) F D Y))
    [Fintype U] [DecidableEq α] [DecidableEq K] [DecidableEq U]
    [DecidableEq F] [DecidableEq D] [DecidableEq Y]

omit [AddCommGroup F] [AddCommGroup D] [AddCommGroup Y] [Fintype U] [DecidableEq U]
    [DecidableEq F] [DecidableEq D] [DecidableEq Y] in
theorem match_lengths :
    ((requests L g).toList.map (fun a =>
       (Radix.search r L.right (offerKey L A) (askKey L A τ g a)).items.length)).sum =
      (hits L A τ g).card := by
  have h := scan_eq L A τ g r (fun _ => (1:ℕ))
  unfold scan at h
  simpa only [Radix.search,map_sum_const,one_mul, sum_const, smul_eq_mul,mul_one] using h

variable {dev : Device} {R T : Spec} {m : Store} {M z : ℕ}
    {req : ℕ → Request α g} {rhs : ℕ → α} {left : ℕ → Ticket α U g}

omit [DecidableEq U] in
theorem count_probe (P : Store → Prop) (hp : Quiet P) (hs : steady P)
    (hr : R.a=24) (hl : T.a=32) (hlo : 40 ≤ R.C) (hw : 18 < dev.words)
    (tab : Rows R L.right r (offerKey L A) rhs)
    (ts : Rows T (tickets L g) l (storedKey L A g) left)
    (order : ((List.range M).map req).Perm (requests L g).toList)
    (prep₁ prep₂ : Code) (d₁ d₂ : ℕ)
    (first : ∀ i < M, RequestKey P dev R prep₁ d₁ i (r.value (askKey L A τ g (req i))))
    (next : ∀ i < M, ∀ j < R.N, rhs j ∈ L.right →
      offerKey L A (rhs j) = askKey L A τ g (req i) →
      KeyFor (AtRow P i) dev R T prep₂ d₂ j (l.value (known L A τ g (req i,rhs j))))
    (fit : Fits dev.limit m) (live : P m) (h18 : m 18 = M) (h19 : m 19 = z)
    (budget : z + countOnly L A τ g r l ≤ dev.limit) :
    Achieves dev (countPass prep₁ prep₂) m
      (passTime R T d₁ d₂ (requests L g).card (hits L A τ g).card)
      fun n => P n ∧ n 18 = 0 ∧ n 19 = ((z + (returns L A τ g).card:ℕ):ℤ) ∧ Fits dev.limit n := by
  have h := run_count P hp hs hr hl hlo hw tab ts (requests L g) req order
    (askKey L A τ g) (fun a b => known L A τ g (a,b)) prep₁ prep₂ d₁ d₂ first next
    fit live h18 h19 budget
  rw [match_lengths L A τ g r] at h
  rw [←count_eq L A τ g r l]
  exact h

end Word3.Probe.Link
