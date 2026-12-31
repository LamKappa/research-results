import RP.SF165.Stop.AtLayer

/-! The global winners change only by disappearance. Their total
credit is exactly the integrated number of trial classes with a
true live prize. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

namespace Layer

variable {f : Cut.Preference V}

def best (g : Net V E D) (R : Finset E) (f : Cut.Preference V) (A : Finset V) :=
  A.filter fun x => ∀ y ∈ A, g.walk R x y → f.key y ≤ f.key x

theorem best_sub (g : Net V E D) (R : Finset E) (f : Cut.Preference V) (A : Finset V) :
    best g R f A ⊆ A := filter_subset _ _

theorem independent (g : Net V E D) (R : Finset E) (f : Cut.Preference V) (A : Finset V) :
    g.independent R (best g R f A) := by
  intro u hu v hv hw
  obtain ⟨ha₁,h₁⟩ := mem_filter.mp hu
  obtain ⟨ha₂,h₂⟩ := mem_filter.mp hv
  exact f.injective (le_antisymm (h₂ _ ha₁ (g.walk_symm hw)) (h₁ _ ha₂ hw))

theorem best_size (g : Net V E D) (R : Finset E) (f : Cut.Preference V) (A : Finset V) :
    (best g R f A).card = g.spread R A := by
  rw [← g.independent_card (independent g R f A)]
  apply congrArg card
  refine Subset.antisymm (image_mono _ (best_sub ..)) ?_
  intro U hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  let X := A.filter fun v => g.walk R x v
  obtain ⟨v,hv,hm⟩ := exists_max_image X f.key ⟨x,mem_filter.mpr ⟨hx,g.walk_self _ _⟩⟩
  obtain ⟨ha,he⟩ := mem_filter.mp hv
  exact mem_image.mpr ⟨v,mem_filter.mpr ⟨ha,fun _ hw hh =>
    hm _ (mem_filter.mpr ⟨hw,g.walk_trans he hh⟩)⟩,(g.block_eq.mpr he).symm⟩

theorem past (hf : f.ordered p univ) (h : R ⊆ H) (hn : n ≤ l) :
    best g H f (liveAt p m l) ⊆ best g R f (liveAt p m n) := by
  intro v hv
  obtain ⟨hv',ht⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨live_anti _ _ hn hv',?_⟩
  intro x _ hw
  apply le_of_not_gt
  intro he
  have hx : x ∈ liveAt p m l :=
    now.mpr ((now.mp hv').trans_le (hf _ (mem_univ _) _ (mem_univ _) he.le))
  exact he.not_ge (ht _ hx (g.lift_walk hw h))

def champion (g : Net V E D) (F K : Finset E) (p : V → ℚ) (a : Finset V → Crown V)
    (w : E → ℚ) (m : Mesh) (f : Cut.Preference V) (n : ℕ) :=
  best g (pool g F K p a w m n) f (liveAt p m n)

def credit (g : Net V E D) (F K : Finset E) (p : V → ℚ) (a : Finset V → Crown V)
    (w : E → ℚ) (m : Mesh) (f : Cut.Preference V) (x : V) :=
  m.last fun n => x ∈ champion g F K p a w m f n

theorem saved (hf : f.ordered p univ) (hc : m.time n < credit g F K p a w m f x) :
    x ∈ champion g F K p a w m f n :=
  Mesh.last_paid (fun _ _ _ hi hx => past hf (grows _ _ _ _ _ _ _ hi) hi hx) hc

theorem available (h : Field g N F K p rank a t o w m) (f : Cut.Preference V) (x : V) :
    credit g F K p a w m f x ≤ p x := by
  apply Mesh.last_le (h.nn _)
  intro n _ hn
  exact (Mesh.crossing (h.heights x).1).mp (now.mp (best_sub _ _ _ _ hn))

theorem credit_sum (hf : f.ordered p univ) :
    (∑ x ∈ live univ p, credit g F K p a w m f x) =
      m.area (fun n => (g.spread (pool g F K p a w m n) (liveAt p m n):ℚ)) := by
  have hsub (n) (_ : n ∈ m.points) : champion g F K p a w m f n ⊆ live univ p :=
    fun _ hv => mem_filter.mpr ⟨mem_univ _,(m.nonnegative n).trans_lt (now.mp (best_sub _ _ _ _ hv))⟩
  have he (n) : g.spread (pool g F K p a w m n) (liveAt p m n) =
      (champion g F K p a w m f n).card := (best_size _ _ _ _).symm
  simp only [he]
  rw [Mesh.area_count _ _ hsub]
  apply sum_congr rfl
  intro x _
  exact (Mesh.first_segment (fun _ _ _ hi hx => past hf (grows _ _ _ _ _ _ _ hi) hi hx)).symm

end Layer

end
end R65.Stop
