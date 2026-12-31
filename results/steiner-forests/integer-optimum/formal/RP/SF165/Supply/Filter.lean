import RP.SF165.Supply.Delivery
import RP.SF165.Supply.Setup
import RP.SF165.Supply.Sketch

/-! Transfer every allowed concrete endpoint to the augmented metric.
Only the auxiliary quotation sees new zero-length edges. -/
namespace R65.Supply
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize prec Menu Setup
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype D]
    [DecidableEq D] {g : Net V E D} {P F : Finset E}
    {R H : Finset D} {Y : Finset (V × V)} {d : D} {l : V → Bit}
    {B S Z : Finset (Mask D)} {i : Mask D}
    {h : History E} {s w : Mask D → ℚ} {τ : ℚ} {b : ListOf D}
    {full : Bool} {j : ℕ} {M : ℚ}

theorem primary_near (hb : b.near g P h M) : (b.primary g P h).near g P h M := by
  intro i hi
  have hsub : ports g P h (b.primary g P h) i ⊆ ports g P h b i := by
    apply union_subset_union _ (Subset.refl _)
    intro d hd
    obtain ⟨k,_,rfl⟩ := mem_image.mp hd
    exact Pouch.has _ _
  exact fun _ hd _ he => hb i (mem_filter.mp hi).1 _ (hsub hd) _ (hsub he)

namespace Pins
variable [QCode V] [QCode D] [QCode E]

omit [QCode V] [QCode E] in
theorem port {m : Option D} (hm : m ∈ (table g P h s τ b full i).choices)
    (k : Width) :
    (table g P h s τ b full i).packet m k ∈ ports g P h b i := by
  cases m with
  | none => exact main_port g P h b i k
  | some d =>
    obtain ⟨_,hp,hd⟩ := table_mode.mp hm
    exact extra_port hp.1 hd

theorem fresh_near {H : Finset D} (hb : b.near g P h M)
    (hs : S ⊆ b.enabled) :
    Sale.Near (graph g P H) (shelf g P h s τ b full) S (g.publicTime P h) M := by
  intro i hi m hm n hn x z
  obtain ⟨hv,hx,_⟩ := project hm
  obtain ⟨hw,hz,_⟩ := project hn
  unfold shelf
  rw [hx,hz]
  exact Pins.within H (hb _ (hs hi) _ (port hv x.1) _ (port hw z.1) x.2 z.2)

omit [QCode V] [QCode D] [QCode E] in
theorem ready_lines (hb : Law g P h b) :
    ∀ i ∈ pool b R H, 0 < g.publicTime P h i :=
  fun _ hi => R67.Net.exposure_iff.mpr (hb.listed (quiet hi).1)

omit [QCode D] [QCode V] [QCode E] [DecidableEq D] [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype D] in
theorem empty (g : Net V E D) (R : Finset D) (Y : Finset (V × V)) :
    Reads g R Y ∅ := by
  intro z hz _ _ _
  simpa only [rows_empty,Submodule.mem_bot] using hz

end Pins

inductive Kind
  | full | preferred | relay
  deriving DecidableEq

namespace Kind

def base (k : Kind) := k == .relay
def all (k : Kind) := k == .full
def view (k : Kind) (g : Net V E D) (P : Finset E) (h : History E) (b : ListOf D) :=
  if k.all then b else b.primary g P h

def setup (k : Kind) := settings k.base

theorem law (k : Kind) (hh : g.Progress P g.cost h) (hb : Law g P h b) :
    Law g P h (k.view g P h b) := by
  unfold view
  split
  · exact hb
  exact hb.primary hh

theorem near (k : Kind) (hb : b.near g P h M) :
    (k.view g P h b).near g P h M := by
  unfold view
  split
  · exact hb
  exact primary_near hb

def choices := [Kind.full,Kind.preferred,Kind.relay]
theorem member (k : Kind) : k ∈ choices := by cases k <;> simp [choices]

end Kind
end
end R65.Supply
