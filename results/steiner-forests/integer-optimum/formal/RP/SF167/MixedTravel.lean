import RP.SF167.RealCost
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

variable [Fintype E] {R : ℚ}

def pairNet : Net V (V × V) D :=
  {g.jobGraph with cost := g.amount,nn := fun _ => g.metric_nn ..}

def carries (F : Finset E) (X : Finset V) (W : Finset (V × V)) :=
  ∀ x ∈ X,∀ y ∈ X,∀ t,g.shortIn F x y t → g.pairNet.shortIn W x y t

def tripVia (F : Finset E) (X : Finset V) (H₀ : Finset (V × V)) (x y : V) (t : ℚ) : Prop :=
  ∀ W, H₀ ⊆ W → g.carries F X W → g.pairNet.shortIn W x y t

def ticketTo (F : Finset E) (X : Finset V) (H₀ : Finset (V × V)) (U : Finset V)
    (x : V) (t : ℚ) :=
  ∃ y ∈ U,y ∈ insert x X ∧ g.tripVia F (insert x X) H₀ x y t

theorem solo (h : (x,y) ∈ W₁) : g.pairNet.shortIn W₁ x y (g.metric x y) :=
  ⟨{(x,y)},singleton_subset_iff.mpr h,
    g.pairNet.walk_edge (mem_singleton_self (x,y)),by simp [bill,pairNet,amount]⟩

theorem raw_trip (hx : x ∈ X) (hy : y ∈ X) (hw : g.shortIn F x y t) (W : Finset (V × V)) :
    g.tripVia F X W x y t := fun _ _ h => h _ hx _ hy t hw

theorem bought_trip (h : (x,y) ∈ W₁) (F : Finset E) (X : Finset V) :
    g.tripVia F X W₁ x y (g.metric x y) := fun _ hs _ => g.solo (hs h)

variable {g}
theorem tripVia.more (h : g.tripVia F X W₁ x y t) (hs : F ⊆ G) (hx : X ⊆ A)
    (hk : W₁ ⊆ W₂) (ht : t ≤ d) : g.tripVia G A W₂ x y d := by
  intro C hc ha
  apply shortIn.mono _ ht
  apply h C (hk.trans hc)
  exact fun _ hu _ hv c h' => ha _ (hx hu) _ (hx hv) c (h'.more hs)

theorem tripVia.trans (h1 : g.tripVia F X W₁ x y t) (h2 : g.tripVia F X W₁ y z d) :
    g.tripVia F X W₁ x z (t+d) := fun _ h h' => (h1 _ h h').trans (h2 _ h h')

theorem ticketTo.more (h : g.ticketTo F X W₁ U x t) (hs : F ⊆ G) (hx : X ⊆ A)
    (hk : W₁ ⊆ W₂) (hu : U ⊆ L) (ht : t ≤ d) :
    g.ticketTo G A W₂ L x d := by
  obtain ⟨y,hy,h0,h⟩ := h
  exact ⟨y,hu hy,insert_subset_insert _ hx h0,h.more hs (insert_subset_insert _ hx) hk ht⟩

theorem tripVia.stop (h : g.tripVia F (insert x X) W₁ x y t)
    (hy : y ∈ X) (hs : y ∈ U ∨ g.ticketTo F X W₁ U y d) (hd : 0 ≤ d) :
    g.ticketTo F X W₁ U x (t+d) := by
  rcases hs with hs|⟨v,hv,he,hw⟩
  · exact ⟨y,hs,mem_insert_of_mem hy,h.more (Subset.refl _) (Subset.refl _)
      (Subset.refl _) (le_add_of_nonneg_right hd)⟩
  rw [insert_eq_of_mem hy] at he hw
  exact ⟨v,hv,mem_insert_of_mem he,
    h.trans (hw.more (Subset.refl _) (subset_insert _ _) (Subset.refl _) le_rfl)⟩

end
end R67.Net
