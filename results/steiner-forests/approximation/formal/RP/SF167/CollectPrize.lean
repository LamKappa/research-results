import RP.SF167.CheckedSwap
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

open ForestDP Anchored
namespace Collection
variable {z : V → V} {c : ℚ}


def unpaid {R : Type} [Zero R] (a : V) (p : V → R) (v r : V) := if r=a then 0 else p v

def objective (T : Finset E) (a : V) (p : V → ℚ) :=
  g.bill T + ∑ v, if g.walk T v a then 0 else p v

def cost (F : Finset E) (a : V) (p : V → ℚ) (z : V → V) :=
  energy (inputs g F {a} p) univ F (unpaid a p) z

theorem upper (hf : g.forest F) (hp : ∀ x, 0 ≤ p x) (a : V) (ht : T ⊆ F) :
    ∃ z, admissible (inputs g F {a} p) univ z ∧ cost g F a p z ≤ objective g T a p := by
  obtain ⟨z,h1,h2,h3,h4⟩ := cheap_labels g hp {a} T
  have h5 : admissible (inputs g F {a} p) univ z :=
    fun x _ => (allowed _ _ _ _ _ _).mpr ⟨g.lift_walk (h1 _) ht,h3 x⟩
  have h6 (i) (hi : i ∈ F) (hn : i ∉ T) :
      z (g.ends i).1 ≠ z (g.ends i).2 := by
    intro he
    have hh := h1 (g.ends i).1
    rw [he] at hh
    have hs : T ⊆ F.erase i := fun _ h => mem_erase.mpr ⟨fun eq => hn (eq ▸ h),ht h⟩
    exact hf i hi (g.lift_walk (g.walk_trans hh (g.walk_symm (h1 _))) hs)
  have eq : (∑ i ∈ F, ForestDP.pair (inputs g F {a} p) z i) = g.bill T := by
    rw [bill]
    have he : ∑ i ∈ T, ForestDP.pair (inputs g F {a} p) z i = ∑ i ∈ T, g.cost i := by
      apply sum_congr rfl
      intro i hi
      exact ite_eq_left (h2 _ _ (g.walk_edge hi))
    rw [← he]
    symm
    apply sum_subset ht
    intro i hi hn
    have hx (v) : i ∉ g.path F v (z v) := fun h => hn (g.path_min (h1 v) ht h)
    simp only [ForestDP.pair,inputs,interaction,ite_eq_right (h6 i hi hn)]
    exact ite_eq_right (fun h => h.elim (hx _) (hx _))
  refine ⟨z,h5,?_⟩
  unfold cost objective energy
  rw [eq,add_comm]
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro v _
  by_cases hw : g.walk T v a
  · have he := mem_singleton.mp (h4 v ⟨a,mem_singleton_self _,hw⟩)
    simp [unpaid,hw,he]
  rw [ite_eq_right hw]
  unfold unpaid
  split
  · exact hp _
  exact le_rfl

theorem lower (hf : g.forest F) (hp : ∀ v, 0 ≤ p v) (hc : consistent g F z)
    (ha : admissible (inputs g F {a} p) univ z) :
    objective g (kept g F z) a p ≤ cost g F a p z := by
  have he : (∑ i ∈ F, ForestDP.pair (inputs g F {a} p) z i) = g.bill (kept g F z) := by
    rw [bill,kept,sum_filter]
    apply sum_congr rfl
    intro i hi
    simp only [ForestDP.pair,inputs,interaction]
    split
    · rfl
    next hn => exact ite_eq_right (mt (hc _ hi) hn)
  unfold cost objective energy
  rw [he,add_comm]
  refine add_le_add (sum_le_sum ?_) le_rfl
  intro v _
  by_cases h : z v=a
  · have hw := reaches_root g hf hc ((allowed _ _ _ _ _ _).mp (ha v (mem_univ _))).1
    rw [h] at hw
    simp [unpaid,hw,h]
  rw [unpaid,ite_eq_right h]
  split
  · exact hp _
  exact le_rfl
end Collection
end
end R67.Net
