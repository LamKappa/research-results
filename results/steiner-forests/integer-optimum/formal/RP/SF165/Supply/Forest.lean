import RP.SF165.Supply.Books

/-! Auxiliary-edge selection by strict decrease of actual connected
components on pivot endpoints. This proof is only about auxiliary names.
It does not use that count to certify original demands. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word sumOver sums nonnegative_sum frozen residual_price label_bill)
open R67.Net (tag)
open R65.Supply.Transport (Trace Frame)
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F A W : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {U J : Finset V} {x v z : V} {e : E} {d : D} {r : Era V E}
    {i j : Mask D} {I B S : Finset (Mask D)} {Y₀ : Finset (V × V)}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D} {full : Bool}

variable {M : Finset D} {X : Finset V}

def anchor (g : Net V E D) (P W : Finset E) (X : Finset V) (x : V) :=
  ∃ v ∈ X,g.walk (P ∪ W) x v

def accessible (g : Net V E D) (P W : Finset E) (X : Finset V) (d : D) :=
  anchor g P W X (g.ask d).1 ∧ anchor g P W X (g.ask d).2

def carried (g : Net V E D) (P W : Finset E) (X : Finset V) :=
  W.filter fun e => anchor g P W X (g.ends e).1

omit [QCode V] [QCode E] [QCode D] [Fintype V] [Fintype D]
     [DecidableEq V] [DecidableEq D] in
theorem anchor_iff (hw : g.walk (P ∪ W) x z) :
    anchor g P W X x ↔ anchor g P W X z := by
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨v,hv,g.walk_trans (g.walk_symm hw) h⟩
  rintro ⟨v,hv,h⟩
  exact ⟨v,hv,g.walk_trans hw h⟩

omit [QCode V] [QCode E] [QCode D] [Fintype V] [Fintype D]
     [DecidableEq V] [DecidableEq D] in
theorem carry_walk (hx : anchor g P W X x) (hw : g.walk (P ∪ W) x z) :
    g.walk (P ∪ carried g P W X) x z := by
  apply g.walk_iff_cut.mpr
  intro l hl
  let m : V → Bit := fun u => if anchor g P W X u then l u else 0
  have hm : g.closed (P ∪ W) m := by
    intro e he
    have h₁ := anchor_iff (X:=X) (g.walk_edge he)
    dsimp only [m]
    rw [←h₁]
    split
    next h =>
      apply hl e
      rcases mem_union.mp he with h'|h'
      · exact mem_union_left _ h'
      exact mem_union_right _ (mem_filter.mpr ⟨h',h⟩)
    rfl
  simpa only [m,ite_eq_left hx,ite_eq_left ((anchor_iff hw).mp hx)] using g.walk_const hw hm

omit [QCode V] [QCode E] [QCode D] [Fintype V] [Fintype D]
     [DecidableEq V] [DecidableEq D] in
theorem anchor.shrink (hx : anchor g P W X x) : anchor g P (carried g P W X) X x := by
  obtain ⟨v,hv,h⟩ := hx
  exact ⟨v,hv,carry_walk ⟨v,hv,h⟩ h⟩

omit [QCode V] [QCode E] [QCode D] [Fintype V] [Fintype D]
     [DecidableEq V] [DecidableEq D] in
theorem accessible.shrink (hx : accessible g P W X d) : accessible g P (carried g P W X) X d :=
  ⟨hx.1.shrink,hx.2.shrink⟩

omit [QCode V] [QCode E] [QCode D] [Fintype V] [Fintype D]
     [DecidableEq V] [DecidableEq D] in
theorem material_mono (hh : H ⊆ M) :
    material P W H ⊆ material P W M := by
  intro t ht
  rcases t with e|d
  · exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp ht)
  exact inr_mem_disjSum.mpr (hh (inr_mem_disjSum.mp ht))

theorem restrict_walk (hh : H ⊆ M)
    (hw : (graph g P M).walk (material P W H) x z) :
    (graph g P H).walk (material P W H) x z := by
  apply (graph g P H).walk_iff_cut.mpr
  intro l hl
  apply (graph g P M).walk_const hw
  intro q hq
  rcases q with e|d
  · exact hl _ hq
  have hd : d ∈ H := inr_mem_disjSum.mp hq
  simpa only [graph,Sum.elim_inr,ite_eq_left hd,ite_eq_left (hh hd)] using hl _ hq

theorem booster (g : Net V E D) (P W : Finset E) (X : Finset V) (M : Finset D)
    (hm : ∀ d ∈ M,accessible g P W X d) :
    ∃ H ⊆ M,H.card ≤ X.card ∧
      ∀ d ∈ M,(graph g P H).walk (material P W H) (g.ask d).1 (g.ask d).2 := by
  let G := graph g P M
  let price (H : Finset D) := G.spread (material P W H) X
  let eligible := M.powerset.filter fun H => H.card + price H ≤ X.card
  have h₀ : (∅ : Finset D) ∈ eligible :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
      by rw [card_empty,zero_add]; exact card_image_le⟩
  obtain ⟨H,hH,hmin⟩ := exists_min_image eligible price ⟨∅,h₀⟩
  obtain ⟨he,hk⟩ := mem_filter.mp hH
  have hs := mem_powerset.mp he
  refine ⟨H,hs,(Nat.le_add_right ..).trans hk,?_⟩
  intro d hd
  apply restrict_walk hs
  by_contra hn
  obtain ⟨⟨x,hx,hw⟩,z,hz,hu⟩ := hm _ hd
  have h₁ : G.walk (material P W H) (g.ask d).1 x :=
    G.lift_walk ((add_walk g P M).mpr hw) add_sub
  have h₂ : G.walk (material P W H) (g.ask d).2 z :=
    G.lift_walk ((add_walk g P M).mpr hu) add_sub
  have hsub : material P W H ⊆ material P W (insert d H) := material_mono (subset_insert ..)
  have hwe : G.walk (material P W (insert d H)) (g.ask d).1 (g.ask d).2 := by
    simpa only [G,graph,Sum.elim_inr,ite_eq_left hd] using
      G.walk_edge (e:=Sum.inr d) (P:=material P W (insert d H))
        (inr_mem_disjSum.mpr (mem_insert_self ..))
  have hlt : price (insert d H)<price H := by
    apply G.spread_strict hsub hx hz
    · intro hw'
      exact hn (G.walk_trans h₁ (G.walk_trans hw' (G.walk_symm h₂)))
    exact G.walk_trans (G.walk_symm (G.lift_walk h₁ hsub))
      (G.walk_trans hwe (G.lift_walk h₂ hsub))
  apply hlt.not_ge
  apply hmin
  have hd' := card_insert_le d H
  exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hd hs),by omega⟩

theorem boosters (g : Net V E D) (P W : Finset E) (X : Finset V) (M : Finset D)
    (hm : ∀ d ∈ M,accessible g P W X d) :
    ∃ H ⊆ M,H.card ≤ X.card ∧
      ∀ d ∈ M,(graph g P H).walk (material P (carried g P W X) H) (g.ask d).1 (g.ask d).2 :=
  booster g P _ X M (fun d hd => (hm d hd).shrink)

end
end R65.Supply.Pins
