import RP.SF85.EulerRent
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


def palette (p : V → ℚ) := insert 0 (univ.image p)
def possible (A : Finset V) (p z : V → ℚ) :=
  ∀ x ∈ A, z x ∈ palette p ∧ p x ≤ z x
def unary (_x : V) (c : ℚ) := c

def prefer (w x y : ℚ) := x=y ∧ w ≤ x
def pairFee (w x y : ℚ) := if prefer w x y then w-x else 0

theorem pairFee_flip (w x y : ℚ) : pairFee w x y = pairFee w y x := by
  by_cases he : x=y
  · rw [he]
  simp [pairFee,prefer,he,Ne.symm he]

theorem pairFee_zero (w x y : ℚ) : pairFee w x y ≤ 0 := by
  unfold pairFee
  split
  next h => exact sub_nonpos.mpr h.2
  exact le_rfl

theorem pairFee_upper (w x : ℚ) : pairFee w x x ≤ w-x := by
  simp only [pairFee,prefer,true_and]
  split
  · exact le_rfl
  next h => exact sub_nonneg.mpr (le_of_not_ge h)

def saving (z : V → ℚ) (i : E) := pairFee (g.cost i) (z (g.ends i).1) (z (g.ends i).2)
def forestCost (A : Finset V) (F : Finset E) (f : V → ℚ → ℚ) (z : V → ℚ) :=
  (∑ v ∈ A, f v (z v)) + ∑ i ∈ F, saving g z i
def keep (F : Finset E) (z : V → ℚ) :=
  F.filter fun i => prefer (g.cost i) (z (g.ends i).1) (z (g.ends i).2)

omit [DecidableEq E] [Fintype V] [DecidableEq V] in
theorem keep_sub (F : Finset E) (z : V → ℚ) : keep g F z ⊆ F := filter_subset _ _

omit [Fintype V] [DecidableEq V] in
theorem same {F : Finset E} (h : g.walk (keep g F z) x y) : z x=z y := by
  unfold walk at h
  induction h with
  | refl => rfl
  | @snoc u v _ he ih =>
    obtain ⟨i,hi,h1⟩ := he
    have hx := (mem_filter.mp (show i ∈ keep g F z by simpa [paid] using hi)).2.1
    change g.ends i = (u,v) ∨ g.ends i=(v,u) at h1
    rcases h1 with h|h
    · exact ih.trans (by simpa [h] using hx)
    exact ih.trans (by simpa [h] using hx.symm)

theorem delivered (hf : g.forest F) (hp : ∀ x, 0 ≤ p x) (hz : possible univ p z) :
    g.score (keep g F z) p ≤ forestCost g univ F unary z := by
  let T := keep g F z
  have h1 (x) : p x ≤ z x := (hz x (mem_univ _)).2
  have ht := g.forest_sub hf (keep_sub g F z)
  have h2 := g.constant_rent ht (fun x => (hp x).trans (h1 x)) (fun _ _ h => same g h)
  have h3 : ∑ i ∈ F, saving g z i = g.bill T - ∑ i ∈ T, z (g.ends i).1 := by
    rw [bill,← sum_sub_distrib]
    unfold T keep
    rw [sum_filter]
    rfl
  unfold score forestCost unary
  rw [h3,h2]
  change g.bill T + g.rent T p ≤ _ 
  linarith only [g.rent_dom h1 T]

omit [DecidableEq V] [DecidableEq E] in
theorem palette_size (p : V → ℚ) : (palette p).card ≤ Fintype.card V + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans_eq card_univ) _)

omit [DecidableEq V] in
theorem assigned (T : Finset E) (p : V → ℚ) :
    possible univ p (g.blockPeak T p) := by
  intro v _
  refine ⟨?_,le_peak _ (g.block_self T v)⟩
  have ht : g.blockPeak T p v ∈ insert 0 ((g.block T v).image p) := max'_mem _ (insert_nonempty _ _)
  exact insert_subset_insert _ (image_mono _ (subset_univ _)) ht

theorem comparison (hf : g.forest F) (ht : T ⊆ F) (p : V → ℚ) :
    forestCost g univ F unary (g.blockPeak T p) ≤ g.score T p := by
  let z := g.blockPeak T p
  have hh (x y : V) (hw : g.walk T x y) : z x=z y :=
    congrArg (peak p) (g.block_eq.mpr hw)
  have h1 := g.constant_rent (g.forest_sub hf ht) (d:=z) (fun _ => peak_nn _ _) hh
  have h2 : (∑ i ∈ T, saving g z i) ≤ g.bill T - ∑ i ∈ T, z (g.ends i).1 := by
    rw [bill,← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    unfold saving
    rw [← hh _ _ (g.walk_edge hi)]
    exact pairFee_upper _ _
  have h3 : (∑ i ∈ F \ T, saving g z i) ≤ 0 :=
    sum_nonpos (fun _ _ => pairFee_zero _ _ _)
  have h4 : g.rent T z = g.rent T p := g.blockPeak_rent T p
  change (∑ v, z v)+(∑ i ∈ F, saving g z i) ≤ g.bill T+g.rent T p
  linarith only [h1,h2,h3,h4,sum_sdiff (f:=saving g z) ht]
end Trim

end
end R85.Net

