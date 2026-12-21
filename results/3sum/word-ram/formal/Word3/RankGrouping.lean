import Word3.RankScore

/-!
A histogram of projected source pairs suffices to evaluate the
target score, even when a source pair is reused in several tuple positions.
The formula is independent of the algorithm used to obtain those histograms.
-/

namespace Word3.Rank
open Finset

variable {A B T Y I : Type} {p d n k : ℕ} [Fact p.Prime]

theorem within_by_label [Fintype T] [DecidableEq T] (s : Finset A)
    (tag : A → T) (hk : 0 < k) (m : (Fin k → A) → ℕ) :
    ∑ u ∈ within s tag k, m u = ∑ e : T, ∑ u ∈ tuples (fiber s tag e) k, m u := by
  let i : Fin k := ⟨0,hk⟩
  rw [← sum_fiberwise _ (fun u => tag (u i))]
  apply sum_congr rfl
  intro e _
  have h : (within s tag k).filter (fun u => tag (u i) = e) = tuples (fiber s tag e) k := by
    ext u
    simp only [mem_filter, mem_within, mem_tuples, fiber]
    constructor
    · rintro ⟨⟨ht, hu⟩,h0⟩ j
      exact ⟨ht j, (hu j i).trans h0⟩
    · intro hu
      exact ⟨⟨fun j => (hu j).1,fun j l => (hu j).2.trans (hu l).2.symm⟩, (hu i).2⟩
  rw [h]

def fromHistogram [Fintype Y] (count : Y → ℕ) (pay : (Fin k → Y) → ℕ) : ℕ :=
  ∑ t : Fin k → Y, (∏ i, count (t i)) * pay t

theorem tuple_histogram [Fintype Y] [DecidableEq Y] (s : Finset A)
    (code : A → Y) (pay : (Fin k → Y) → ℕ) :
    ∑ u ∈ tuples s k, pay (code ∘ u) =
      fromHistogram (fun t => (fiber s code t).card) pay := by
  rw [← sum_fiberwise _ (fun u => code ∘ u)]
  unfold fromHistogram
  apply sum_congr rfl
  intro t _
  have h : (tuples s k).filter (fun u => code ∘ u = t) =
      Fintype.piFinset (fun i : Fin k => fiber s code (t i)) := by
    ext u
    simp only [mem_filter, mem_tuples, Fintype.mem_piFinset, fiber]
    exact ⟨fun h i => ⟨h.1 i, congrFun h.2 i⟩,
      fun h => ⟨fun i => (h i).1, funext fun i => (h i).2⟩⟩
  refine (sum_const_nat (m := pay t) (fun u hu =>
    congrArg pay (mem_filter.mp hu).2)).trans ?_
  rw [h, Fintype.card_piFinset]

variable [Fintype I] [DecidableEq I]

def detBit (m : Matrix I I (ZMod p)) : ℕ := if m.det ≠ 0 then 1 else 0

theorem grouped_minors [Fintype T] [DecidableEq T] [Fintype Y] [DecidableEq Y]
    (s : Finset A) (tag : A → T) (hk : 0 < k)
    (enum : I ≃ Fin n) (cols : (Fin k → A) → I → Dig p d)
    (code : Frame d n → A → Y)
    (mat : Frame d n → (Fin k → Y) → Matrix I I (ZMod p))
    (hm : ∀ z u, minor enum (cols u) z = mat z (code z ∘ u)) :
    ∑ u ∈ within s tag k, minors enum (cols u) =
      ∑ e : T, ∑ z : Frame d n, fromHistogram
        (fun t => (fiber (fiber s tag e) (code z) t).card)
        (fun ts => detBit (mat z ts)) := by
  rw [within_by_label _ _ hk]
  apply sum_congr rfl
  intro e _
  simp only [minors, card_filter, hm]
  rw [sum_comm]
  exact sum_congr rfl fun z _ =>
    tuple_histogram _ (code z) (fun t => detBit (mat z t))

def project (z : Frame d n) (v : Dig p d) : Dig p n := fun i => v (coord z i)

def bMatrix (t : Fin k → Dig p k) : Matrix (Fin k) (Fin k) (ZMod p) :=
  Matrix.of fun i j => t j i

theorem bScore_grouped [Fintype T] [DecidableEq T]
    (s : Finset A) (x : A → Dig p d) (tag : A → T) (hk : 0 < k) :
    bScore s x tag k =
      ∑ e : T, ∑ z : Frame d k, fromHistogram
        (fun t => (fiber (fiber s tag e) (project z ∘ x) t).card)
        (fun ts : Fin k → Dig p k => detBit (bMatrix ts)) :=
  grouped_minors s tag hk (Equiv.refl _) (fun u => x ∘ u)
    (fun z => project z ∘ x) (fun _ => bMatrix) (fun _ _ => rfl)

abbrev PairType (p k : ℕ) := Dig p (k+k) × Dig p (k+k)

def pairCode (x : A → Dig p d) (y : B → Dig p d)
    (z : Frame d (k+k)) (r : A × B) : PairType p k :=
  (project z (x r.1), project z (y r.2))

def cMatrix (target : Dig p (k+k)) (t : Fin k → PairType p k) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) (ZMod p) :=
  Matrix.of fun i j =>
    Sum.elim (fun a => (t a).1) (fun a => (t a).1 + (t a).2 - target) j (finSumFinEquiv i)

theorem cTarget_grouped [Fintype T] [DecidableEq T]
    (s : Finset (A × B)) (x : A → Dig p d) (y : B → Dig p d) (target : Dig p d)
    (tag : A × B → T) (hk : 0 < k) :
    cTarget s (first x) (residual x y target) tag k =
      ∑ e : T, ∑ z : Frame d (k+k), fromHistogram
        (fun t => (fiber (fiber s tag e) (pairCode x y z) t).card)
        (fun ts : Fin k → PairType p k => detBit (cMatrix (project z target) ts)) := by
  refine grouped_minors s tag hk finSumFinEquiv (columns (first x) (residual x y target))
    (pairCode x y) (fun z => cMatrix (project z target)) ?_
  intro z u
  apply Matrix.ext
  intro i j
  cases j <;> rfl

omit [Fact p.Prime] in
/-- Pair histograms are products of source indicators summed over actual
records. An exact weighted readout supplies these same values. -/
theorem pair_count_indicators (s : Finset (A × B)) (x : A → Dig p d) (y : B → Dig p d)
    (z : Frame d (k+k)) (t : PairType p k) :
    (fiber s (pairCode x y z) t).card =
      ∑ r ∈ s, (if project z (x r.1) = t.1 then 1 else 0) *
        (if project z (y r.2) = t.2 then 1 else 0) := by
  rw [fiber, card_filter]
  apply sum_congr rfl
  intro r _
  by_cases h1 : project z (x r.1) = t.1 <;> by_cases h2 : project z (y r.2) = t.2 <;>
    simp [pairCode, Prod.ext_iff, h1,h2]

theorem source_type_count (p k : ℕ) [Fact p.Prime] :
    Fintype.card (Dig p k) = p^k := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

theorem pair_type_count (p k : ℕ) [Fact p.Prime] :
    Fintype.card (PairType p k) = p^(k+k) * p^(k+k) := by
  rw [Fintype.card_prod, source_type_count]

end Word3.Rank
