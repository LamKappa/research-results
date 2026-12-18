import RP.SF85.DeskMesh
namespace R85.Net.Band
noncomputable section
open Finset
open scoped Classical
open Collection ForestDP
variable {V E D : Type} [QCode V] [QCode E] [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk
variable {h f e : Claim V E}

variable {t₀ : Table g N p L} {m₀ u₀ : V → V → ℚ} {f₀ : V → V → Claim V E}
  {w₀ : List (V × V)} {τ : List V}


def arcAt (m : V → V → ℚ) (p : V → ℚ) (L : Finset V) (x y : V) :=
  m x y + margin (peak p L)

def draftPrices (g : Net V E D) (N : Finset E) (p : V → ℚ) (L H : Finset V)
    (m : V → V → ℚ) (n : ℕ) (x y : V) :=
  let P := planPrices g N (arcAt m p L) p H x y n
  (insert (m x y) P).min' (insert_nonempty _ _)

def fittingPlans (g : Net V E D) (N : Finset E) (p : V → ℚ) (L H : Finset V)
    (m : V → V → ℚ) (n : ℕ) (x y : V) :=
  (scripts g N (arcAt m p L) n {x}).filter fun r =>
    y ∈ r.1.1 ∧ net p (r.1.1 ∩ H) r.1.2 = draftPrices g N p L H m n x y

def draft (g : Net V E D) (N : Finset E) (p : V → ℚ) (L H : Finset V)
    (m : V → V → ℚ) (f : Sheet V E) (n : ℕ) : Sheet V E :=
  square univ.serial (nil V E) fun x y =>
    match (fittingPlans g N p L H m n x y).serial.head? with
    | none => f x y
    | some r => accept (weave g p f {x} (nil V E) r.2) (r.1.1 ∩ H)

omit [QCode E] in
theorem old_price (g : Net V E D) (N : Finset E) (p : V → ℚ) (L H : Finset V)
    (m : V → V → ℚ) (n : ℕ) (x y : V)
    (he : (fittingPlans g N p L H m n x y).serial.head? = none) :
    draftPrices g N p L H m n x y = m x y := by
  have hp : draftPrices g N p L H m n x y ∈
      insert (m x y) (planPrices g N (arcAt m p L) p H x y n) := min'_mem _ _
  rcases mem_insert.mp hp with h|h
  · exact h
  obtain ⟨⟨S,c⟩,hs,hc⟩ := mem_image.mp h
  obtain ⟨j,hj⟩ := backptr (mem_filter.mp hs).1
  have h1 : ((S,c),j) ∈ fittingPlans g N p L H m n x y :=
    mem_filter.mpr ⟨hj,(mem_filter.mp hs).2,hc⟩
  have h2 := mem_serial.mpr h1
  rw [List.head?_eq_none_iff.mp he] at h2
  contradiction

theorem supports_draft (hp : ∀ v, 0 ≤ p v)
    (hf : Backed t₀ f₀) (hd : Disjoint L H) (n : ℕ) :
    Supports g N p (L ∪ H) (tempCost t₀ H (peak p L) n) (draft g N p L H t₀.toll f₀ n) := by
  intro x y hw
  unfold draft
  rw [square_eq (by simp)]
  cases he : (fittingPlans g N p L H t₀.toll n x y).serial.head? with
  | none =>
    exact (hf _ _ hw).toValid.weaken (Subset.refl _) subset_union_left
      (old_price _ _ _ _ _ _ _ _ _ he).ge
  | some r =>
    obtain ⟨⟨S,c⟩,j⟩ := r
    have h1 : ((S,c),j) ∈ fittingPlans g N p L H t₀.toll n x y :=
      mem_serial.mp (List.mem_of_mem_head? (by simp [he]))
    obtain ⟨hs,hy,hc⟩ := mem_filter.mp h1
    have hj : ((S,c),j) ∈ scripts g N (t₀.arc (peak p L)) n {x} := hs
    obtain ⟨h2,h3⟩ := follow hp le_rfl hf hj (nil_ok g N p L x)
    rw [zero_add] at h3
    exact (accept_ok h3 hd).weaken (insert_subset (h2 (mem_singleton_self _))
      (singleton_subset_iff.mpr hy)) (Subset.refl _) (le_of_eq hc)
end Desk
end
end R85.Net.Band

