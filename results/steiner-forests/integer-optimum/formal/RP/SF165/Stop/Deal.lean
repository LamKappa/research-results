import RP.SF165.Stop.EntryData

/-! There is a single vector of discounted prices for all components.
An old point keeps its full prize, as does every point of a component
whose first mark is already old. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}


variable [QCode V] {Y₀ : Type} {A₀ : Flow V Y₀} {v₀ : V}

variable {M : Finset V} {y₀ : Y₀} {z : Shop V}


def adjust (g : Net V E D) (F K : Finset E) (p : V → ℚ) (a : Finset V → Crown V)
    (w : E → ℚ) (m : Mesh) (M : Finset V) (v : V) :=
  let U := g.block F v
  Body.lowerTo (sheet g F K p a w m U) (a U).j (a U).u M v

omit [QCode V] in
theorem adjust_at (hu : U ∈ g.parts F) (hv : v ∈ live U p) :
    adjust g F K p a w m M v =
    Body.lowerTo (sheet g F K p a w m U) (a U).j (a U).u M v := by
  unfold adjust
  rw [← (g.eq_of_in_part hu v).mp (mem_filter.mp hv).1]

omit [QCode V] in
theorem adjust_range (hn : ∀ v, 0 ≤ p v) (v : V) :
    0 ≤ adjust g F K p a w m M v ∧ adjust g F K p a w m M v ≤ p v := by
  let U := g.block F v
  have hc : 0 ≤ Body.ceiling (sheet g F K p a w m U) (a U).j (a U).u M := by
    unfold Body.ceiling
    split
    · exact hn _
    exact (hn _).trans (le_max_right _ _)
  dsimp only [adjust,Body.lowerTo]
  split
  · exact ⟨hn _,le_rfl⟩
  exact ⟨le_min (hn _) hc,min_le_left _ _⟩

namespace Field

variable (h : Field g N F K z.prize z.priority a t o w m)
include h

theorem authorize (hu : U ∈ g.parts F) (hp : 0 < peak z.prize U)
    (hz : z.Ok) (ho : z.origin = live univ z.prize) (ha : z.allow = true)
    (he : z.fresh = live univ z.prize \ M) :
    Body.Favor g N (sheet g F K z.prize a w m U) (preference g F z.prize a) z (a U).j (a U).u M := by
  have hc := h.crop hu hp
  obtain ⟨_,hj,hw,hs,hl,hr,hj'⟩ := (h.owners _ hu).active hp
  have hw' : (a U).u ∈ (live U z.prize).erase (a U).v :=
    mem_erase.mpr ⟨(mem_erase.mp hw).1,mem_filter.mpr ⟨(mem_erase.mp hw).2,hl⟩⟩
  refine ⟨hc.act,hz,hc.order,hc.head,hc.second,hc.visible,hc.other,hw',ha,hr,
    fun hlt => hj' (hlt.trans_eq hj),h.grant hu hp,ho.symm ▸ hs,?_⟩
  intro x hx hn
  rw [he]
  exact mem_sdiff.mpr ⟨support_sub _ _ hx,hn⟩

end Field

end
end R65.Stop
