import RP.SF167.Parcel
import RP.SF167.MeterTotal
import RP.SF167.ThinSlice
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
    {ι : Type} [DecidableEq ι] {Z Z₁ Z₂ : Finset ι} {f : ι → Pouch D} {r : ι → V}
    {vₜ : ι × Arm → V} {i₀ j₀ : ι} {z₀ : ι × Arm} {y₀ b₀ u₀ tax : ι → ℚ}
    {b₁ t₀ D₀ R₀ h₁ h₂ δ₀ : ℚ} {r₀ k n m N₀ : ℕ}
    {pkg : Patch V E}
open Parcel


namespace Posts
variable (h : g.Posts K A)

def addrOf (x : V) := g.bill (g.path K (h.head (g.strandAt K A x)) x)
def markAt (d : ℚ) (x : V) := ⌊h.addrOf x/d⌋₊
def location (n j : ℕ) (d : ℚ) (x : V) := shifted n j (h.markAt d x)

omit [Fintype E] in
theorem up (hd : 0 < d) (x : V) : h.addrOf x < ((h.markAt d x:ℚ)+1)*d :=
  (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)

omit [Fintype E] in
theorem down (hd : 0 < d) (x : V) : (h.markAt d x:ℚ)*d ≤ h.addrOf x :=
  (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (g.bill_nn _) hd.le))

omit [Fintype E] in
theorem index_near (hd : 0 < d) (hxy : h.addrOf x - h.addrOf y ≤ d) :
    h.markAt d x ≤ h.markAt d y + 1 := by
  by_contra! hn
  have h1 : (h.markAt d y:ℚ)+2 ≤ h.markAt d x := by
    exact_mod_cast (show h.markAt d y+2 ≤ h.markAt d x by omega)
  linarith only [mul_le_mul_of_nonneg_right h1 hd.le,h.down hd x,h.up hd y,hxy]

omit [Fintype E] in
theorem width (hd : 0 < d) (hn : 0 < n)
    (he : h.location n m d x = h.location n m d y) :
    h.addrOf x - h.addrOf y ≤ (n:ℚ)*d := by
  have h1 : (h.markAt d x:ℚ)+1 ≤ (h.markAt d y:ℚ)+(n:ℚ) := by
    exact_mod_cast (show h.markAt d x + 1 ≤ h.markAt d y + n from
      interval_index hn he)
  linarith only [h.up hd x,h.down hd y,mul_le_mul_of_nonneg_right h1 hd.le]

omit [Fintype E] in
theorem step_back (hd : 0 < d) (hxy : h.addrOf x ≤ h.addrOf y) :
    h.location n m d x ≤ h.location n m d y :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.floor_mono
    (div_le_div_of_nonneg_right hxy hd.le)) _)

omit [Fintype E] in
theorem same_line (hf : g.forest K) (hx : x ∈ g.vertices K) (hy : y ∈ g.vertices K)
    (he : g.strandAt K A x=g.strandAt K A y) :
    g.walk K x y ∧
    (g.path K (h.head (g.strandAt K A x)) x ⊆ g.path K (h.head (g.strandAt K A x)) y ∨
     g.path K (h.head (g.strandAt K A x)) y ⊆ g.path K (h.head (g.strandAt K A x)) x) := by
  have h1 := g.strand_at A hx
  have h2 := g.strand_at A hy
  rw [←he] at h2
  have hs := h.onTop hf h1
  have ht := h.onTop hf h2
  exact ⟨g.walk_trans (g.walk_symm (g.between_walk hs)) (g.between_walk ht),
    g.path_order (h.ready _ (g.at_label h1)) hs ht⟩

omit [Fintype E] in
theorem same_cell (hf : g.forest K) (hd : 0 < d) (hn : 0 < n)
    (hx : x ∈ g.vertices K) (hy : y ∈ g.vertices K)
    (he : g.strandAt K A x=g.strandAt K A y) (hh : h.location n m d x = h.location n m d y) :
    g.within x y ((n:ℚ)*d) := by
  obtain ⟨hw,h0⟩ := h.same_line hf hx hy he
  have hx' := g.between_walk (h.onTop hf (g.strand_at A hx))
  have hy' := g.walk_trans hx' hw
  refine ⟨_,g.path_walk hf hw,?_⟩
  have h1 := h.width hd hn hh
  have h2 := h.width hd hn hh.symm
  unfold addrOf at h1 h2
  rw [←he] at h1 h2
  rcases h0 with h0|h0
  · rw [g.path_delete hf hx' hy' h0];linarith only [h2,g.bill_diff h0]
  rw [g.path_symm,g.path_delete hf hy' hx' h0];linarith only [h1,g.bill_diff h0]

end Posts

end
end R67.Net
