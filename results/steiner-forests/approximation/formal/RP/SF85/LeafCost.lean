import RP.SF85.PeelLeaf
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

namespace Trim
variable {z : V → ℚ} {f : V → ℚ → ℚ} {c c' : ℚ}


def labels (p : V → ℚ) (x : V) := (palette p).filter (fun a => p x ≤ a)
def least {α : Type} [LinearOrder α] (A : Finset α) (cost : α → ℚ) (ha : A.Nonempty) :=
  let keep := A.filter fun k => ∀ i ∈ A, cost k ≤ cost i
  have h : keep.Nonempty := by
    obtain ⟨i,hi,he⟩ := A.exists_min_image cost ha
    exact ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
  keep.min' h

theorem least_ok {α : Type} [LinearOrder α] (A : Finset α) (cost : α → ℚ)
    (ha : A.Nonempty) :
    least A cost ha ∈ A ∧ ∀ x ∈ A, cost (least A cost ha) ≤ cost x := by
  unfold least
  dsimp only
  exact mem_filter.mp (min'_mem _ _)

omit [DecidableEq V] in
theorem label_size (p : V → ℚ) (x : V) :
    (labels p x).card ≤ Fintype.card V+1 :=
  (card_filter_le _ _).trans (palette_size _)
omit [DecidableEq V] in
theorem default_label (p : V → ℚ) (x : V) : (labels p x).Nonempty :=
  ⟨p x,mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem p (mem_univ x)),le_refl _⟩⟩

def best (p : V → ℚ) (x : V) (f : ℚ → ℚ) := least (labels p x) f (default_label p x)

omit [DecidableEq V] in
theorem best_mem (p : V → ℚ) (x : V) (f : ℚ → ℚ) :
    best p x f ∈ palette p ∧ p x ≤ best p x f :=
  mem_filter.mp (least_ok _ _ _).1

omit [DecidableEq V] in
theorem best_le (p : V → ℚ) (x : V) (f : ℚ → ℚ) (hh : c ∈ palette p ∧ p x ≤ c) :
    f (best p x f) ≤ f c := (least_ok _ _ _).2 _ (mem_filter.mpr hh)

def quote (f : V → ℚ → ℚ) (x : V) (i : E) (v a : ℚ) :=
  f x a + pairFee (g.cost i) a v
def updated (p : V → ℚ) (f : V → ℚ → ℚ) (x v : V) (i : E) (w : V) (c : ℚ) :=
  f w c + if w=v then (quote g f x i c) (best p x (quote g f x i c)) else 0
def extend (p : V → ℚ) (f : V → ℚ → ℚ) (x v : V) (i : E) (z : V → ℚ) :=
  Function.update z x (best p x (quote g f x i (z v)))

variable {g}
theorem update_at (h : Leaf g F x v i) (hs : g.vertices F ⊆ A)
    (p : V → ℚ) (f : V → ℚ → ℚ) (z : V → ℚ) :
    forestCost g (A.erase x) (F.erase i) (updated g p f x v i) z =
    forestCost g (A.erase x) (F.erase i) f z +
      quote g f x i (z v) (best p x (quote g f x i (z v))) := by
  have hv : v ∈ A.erase x := mem_erase.mpr ⟨h.distinct.symm,(h.points hs).2⟩
  unfold updated forestCost
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left hv,add_right_comm]

theorem extend_price (h : Leaf g F x v i) (hs : g.vertices F ⊆ A)
    (p : V → ℚ) (f : V → ℚ → ℚ) (z : V → ℚ) :
    forestCost g A F f (extend g p f x v i z) =
    forestCost g (A.erase x) (F.erase i) (updated g p f x v i) z := by
  rw [h.split hs,update_at h hs]
  unfold extend
  rw [h.old,Function.update_self,Function.update_of_ne h.distinct.symm]
  rfl

theorem decrease (h : Leaf g F x v i) (hs : g.vertices F ⊆ A)
    (hz : possible A p z) (f : V → ℚ → ℚ) :
    forestCost g (A.erase x) (F.erase i) (updated g p f x v i) z ≤
      forestCost g A F f z := by
  rw [h.split hs,update_at h hs]
  exact add_le_add le_rfl (best_le p x (quote g f x i (z v)) (hz _ (h.points hs).1))

end Trim

end
end R85.Net

