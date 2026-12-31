import RP.SF167.RawStack
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable [Fintype E] {ι : Type} {Z Z₁ Z₂ : Finset ι}
   {r s vₜ : ι → V} {y₀ m : ι → ℚ} {D₀ D₁ R δ α β : ℚ} {i₀ j₀ : ι}

variable [DecidableEq ι] {y b₀ : ι → ℚ} {levels seen : Finset ℚ} {γ δ₀ κ ρ : ℚ}
  {root : Finset E} {X₀ : Finset V} {ℓ : ι → ℚ}

variable {q : Rack V E} {z₀ : Patch V E} {L₁ L₂ : Finset ℚ}
   {rise : ℚ → ℚ} {r₀ : ℕ}


def hooksBill (levels : Finset ℚ) (q : Rack V E) :=
  ∑ t ∈ levels,g.fare (q t).legs

def spill (root : Finset E) (levels : Finset ℚ) (q : Rack V E) (F : Finset E) (D₀ : ℚ) :=
  D₀*(g.bill (raw root levels q \ F)+g.hooksBill levels q)

theorem hooks_added (ht : t ∈ levels) :
    g.hooksBill levels (patchIn q t z₀) ≤ g.hooksBill levels q + g.fare z₀.legs := by
  unfold hooksBill
  rw [← sum_erase_add _ _ ht,← sum_erase_add _ (fun u => g.fare (q u).legs) ht,
    add_assoc,patch_here]
  apply add_le_add
  · apply le_of_eq
    apply sum_congr rfl
    intro u hu
    rw [patch_else _ (mem_erase.mp hu).1]
  exact g.fare_union _ _

theorem spill_added (ht : t ∈ levels) (hD : 0 ≤ D₀) :
    g.spill root levels (patchIn q t z₀) F D₀ ≤ g.spill root levels q F D₀+
      D₀*(g.bill (z₀.body \ F)+g.fare z₀.legs) := by
  unfold spill
  rw [patch_raw ht,union_sdiff_distrib,←mul_add]
  apply mul_le_mul_of_nonneg_left _ hD
  rw [add_add_add_comm (g.bill _)]
  exact add_le_add (g.union_le ..) (g.hooks_added ht)

theorem spill_good (hs : G ⊆ F) (hd : 0 ≤ D₀) :
    g.spill root levels q F D₀ ≤ g.spill root levels q G D₀ :=
  mul_le_mul_of_nonneg_left (add_le_add (g.bill_mono
    (sdiff_subset_sdiff (Subset.refl _) hs)) le_rfl) hd

def headroom (κ : ℚ) (r₀ : ℕ) (levels seen : Finset ℚ) (t : ℚ) :=
  κ*((r₀:ℚ)*heightAt levels t + heightAt seen t)

def distancePay (κ ρ : ℚ) (r₀ : ℕ) (seen : Finset ℚ) (t : ℚ) :=
  (κ+ρ)*t*((r₀:ℚ)+ if t ∈ seen then 1 else 0)

def included (Z₁ Z₂ : Finset ι) (b₀ : ι → ℚ) (seen : Finset ℚ) :=
  Z₁ ∪ Z₂.filter fun i => b₀ i ∈ seen

theorem bin_included (ht : t ∈ seen) :
    binAt b₀ (included Z₁ Z₂ b₀ seen) t= binAt b₀ Z₁ t ∪ binAt b₀ Z₂ t := by
  ext i
  simp only [bin_iff,included,mem_union,mem_filter]
  grind

theorem bin_excluded (ht : t ∉ seen) :
    binAt b₀ (included Z₁ Z₂ b₀ seen) t= binAt b₀ Z₁ t := by
  ext i
  simp only [bin_iff,included,mem_union,mem_filter]
  grind

theorem rise_step (h : c ∉ seen) :
    headroom κ r₀ levels (insert c seen) t =
      headroom κ r₀ levels seen t + if c<t then κ*c else 0 := by
  unfold headroom heightAt levelsBelow
  rw [filter_insert]
  split
  · rw [sum_insert (fun hi => h (mem_filter.mp hi).1)]
    ring
  simp

omit [DecidableEq ι] in
theorem climb (s : SideScale Z y b₀ levels γ)
    (h₀ : 0 ≤ κ) (hseen : seen ⊆ levels)
    (hρ : κ*((r₀:ℚ)+1)*(2*γ) ≤ ρ)
    (hi : i₀ ∈ binAt b₀ Z t) : headroom κ r₀ levels seen t ≤ ρ*y i₀ := by
  obtain ⟨hi',he⟩ := bin_iff.mp hi
  subst t
  have h₁ := s.height_mono hseen (b₀ i₀)
  have h₂ := s.lower hi'
  unfold headroom
  calc
    _ ≤ κ*((r₀:ℚ)*(2*γ*y i₀)+2*γ*y i₀) := by gcongr; exact h₁.trans h₂
    _ = κ*((r₀:ℚ)+1)*(2*γ)*y i₀ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hρ (s.positive _ hi').le

end
end R67.Net
