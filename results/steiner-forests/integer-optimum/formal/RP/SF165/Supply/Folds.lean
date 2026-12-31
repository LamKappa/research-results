import RP.SF165.Supply.Wire
import RP.SF165.Supply.Anchor

/-! A used-up ordinary block places the separated auxiliary endpoint
in reach of the marked forest without using its own auxiliary edge.
At two simultaneous copies this would force that edge into the
pruned forest. -/
namespace R65.Supply.Activation
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Net (tag)
open scoped Classical

open R65.Supply.Pins (Task Material material graph ship add Identifies)
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E]
    [DecidableEq D] [Fintype D] [QCode V] [QCode D] [QCode E]
    {g : Net V E D} {P F A W Z L : Finset E} {B : Finset (Mask D)}
    {R H : Finset D} {X J U : Finset V} {T K C K₀ : Finset (Material E D)}
    {e f : Material E D} {d : D} {x y : V} {m l : V → Bit} {z z' i j : Mask D}

open R67.Era (word Occ book at_book parent_part owners owner_iff tree tree_sub
  letter weight total timesOf mem_times showing events)
open R67.Era.Season (Scene)
open R65.Supply.Pins (Witnessed)
open R65.Supply.Transport (side)
variable {R₀ : Finset (Era V E)} {h : History E} {Y : ℚ}
    {o o' : Occ V E} {r : Era V E} [q₀ : R67.Era.Season.Precision]
    {c : Scene g P F h Y R₀} {U' : Finset V}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D}

namespace Skeleton
variable (a : Skeleton g P (tree g P F J \ Z) H R B (score g P R₀))

theorem returns (c : Scene g P F h Y R₀) (hz : Witnessed g R₀ R Z)
    (ho : o ∈ book g R₀) (hu : a.quiet o.2) (hd : Own g P H o.2 d)
    (hm : a.idle (tree g P F J) o.2=0)
    (hx : x ∈ o.2) (hy : y ∉ o.2) (hw : g.walk (P ∪ tree g P F J) x y) :
    ∃ v ∈ (graph g P H).vertices a.lines,
      (graph g P H).walk (a.forest.erase (Sum.inr d)) x v := by
  let G := graph g P H
  let Good (v : V) := G.walk (a.forest.erase (Sum.inr d)) x v
  let color (v : V) : Bit := if Good v then tag o.2 v else 0
  by_contra! hn
  have hsame (j : E) (he : j ∈ P ∪ tree g P F J)
      (hj : g.jump (tag o.2) j=0) : color (g.ends j).1=color (g.ends j).2 := by
    have heq := sub_eq_zero.mp hj
    have h₀ := R67.Net.tagged.mp heq
    by_cases h₁ : (g.ends j).1 ∈ o.2
    · have h₂ := h₀.mp h₁
      have hh : j ∈ P ∪ (tree g P F J \ Z) := by
        rcases mem_union.mp he with ht|ht
        · exact mem_union_left _ ht
        exact mem_union_right _ (mem_sdiff.mpr ⟨ht,fun h =>
          hz.no_inside c ho (a.avoiding hu) h h₁ h₂⟩)
      have hk := internal_link c.clock ho hd a.ordered hh h₁ h₂
      have hg : Good (g.ends j).1 ↔ Good (g.ends j).2 :=
        ⟨fun h => G.walk_trans h hk,fun h => G.walk_trans h (G.walk_symm hk)⟩
      simp only [color,hg,heq]
    simp [color,tag,h₁,mt h₀.mpr h₁]
  have hc : g.closed (P ∪ tree g P F J) color := by
    intro j he
    by_cases hj : g.jump (tag o.2) j=0
    · exact hsame j he hj
    have h₁ : j ∈ tree g P F J :=
      (mem_union.mp he).resolve_left fun h => hj (sub_eq_zero.mpr (hd.base _ h))
    have h₂ := a.alive (a.complete hm (mem_filter.mpr ⟨h₁,hj⟩))
    have ht := a.true_wire hu h₂ hj
    have hv := G.vertices_pair ht
    have hn₁ : ¬Good (g.ends j).1 := hn _ hv.1
    have hn₂ : ¬Good (g.ends j).2 := hn _ hv.2
    simp only [color,ite_eq_right hn₁,ite_eq_right hn₂]
  have he : color x=color y := g.walk_const hw hc
  have hr : Good x := G.walk_self .. 
  simp [color,hr,tag,hx,hy] at he

theorem both (c : Scene g P F h Y R₀) (hz : Witnessed g R₀ R Z)
    (ho : o ∈ book g R₀) (hu : a.quiet o.2) (hd : Own g P H o.2 d)
    (hm : a.idle (tree g P F J) o.2=0)
    (ho' : o' ∈ book g R₀) (hu' : a.quiet o'.2) (hd' : Own g P H o'.2 d)
    (hm' : a.idle (tree g P F J) o'.2=0)
    (hs : o.1=o'.1) (hne : o.2≠o'.2) (hj : g.target P F d=J) :
    Sum.inr d ∈ a.lines := by
  obtain ⟨x,hx,hX⟩ := Transport.inside hd.separates
  obtain ⟨y,hy,hY⟩ := Transport.inside hd'.separates
  have hv : ∀ v ∈ o.2,v ∉ o'.2 := by
    intro v ha hb
    have h₁ := (g.eq_of_in_part (parent_part (at_book.mp ho).2) v).mp ha
    have h₂ := (g.eq_of_in_part (parent_part (at_book.mp ho').2) v).mp hb
    rw [hs] at h₁
    exact hne (h₁.trans h₂.symm)
  have hw := Pins.join c hj
  have hk := hd.included a.ordered
  have hp : ((graph g P H).ends (Sum.inr d))=g.ask d := ite_eq_left hd.eligible
  apply a.stem.essential hk <;> rw [hp]
  · rcases hX with rfl|rfl <;> rcases hY with rfl|rfl
    · exact (hv _ hx hy).elim
    · exact a.returns c hz ho hu hd hm hx (fun h => hv _ h hy) hw
    · exact a.returns c hz ho' hu' hd' hm' hy (hv _ hx) hw
    exact (hv _ hx hy).elim
  rcases hX with rfl|rfl <;> rcases hY with rfl|rfl
  · exact (hv _ hx hy).elim
  · exact a.returns c hz ho' hu' hd' hm' hy (hv _ hx) (g.walk_symm hw)
  · exact a.returns c hz ho hu hd hm hx (fun h => hv _ h hy) (g.walk_symm hw)
  exact (hv _ hx hy).elim

theorem together (c : Scene g P F h Y R₀) (hz : Witnessed g R₀ R Z)
    (ho : o ∈ book g R₀) (hu : a.quiet o.2) (hd : Own g P H o.2 d)
    (ho' : o' ∈ book g R₀) (hu' : a.quiet o'.2) (hd' : Own g P H o'.2 d)
    (hs : o.1=o'.1) (hne : o.2≠o'.2) (hj : g.target P F d=J)
    (hw : weight g (tree g P F J) o=2) :
    0 < a.idle (tree g P F J) o.2 ∨ 0 < a.idle (tree g P F J) o'.2 := by
  by_contra! hn
  have h₁ := Nat.eq_zero_of_le_zero hn.1
  have h₂ := Nat.eq_zero_of_le_zero hn.2
  exact a.dual hu hd sdiff_subset hw h₁ (a.both c hz ho hu hd h₁ ho' hu' hd' h₂ hs hne hj)

end Skeleton
end
end R65.Supply.Activation
