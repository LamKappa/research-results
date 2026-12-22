import RP.SF167.TreeOffer
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}

open R67.Split

def Authorized (F : Finset E) (p d : V → ℚ) (S U : Finset V) (R : Finset E) :=
  (S ∩ U = ∅ → R = ∅) ∧
  ((S ∩ U).Nonempty → ∃ a ∈ U, ∀ B ⊆ U, Untouched (g.face F a) R (S ∩ U) B →
      (∑ v ∈ S ∩ U, d v) - peak d (S ∩ U) + (∑ v ∈ B, p v) ≤ g.bill R)

/-- The big deletion is a union on physical edge IDs. -/
theorem authorize (h : g.Prices F M p d) (S : Finset V) :
    ∃ T ⊆ F, ∀ U ∈ g.parts F, g.Authorized F p d S U (g.partEdges F T U) := by
  have one (U : Finset V) : ∃ R ⊆ g.partEdges F F U, U ∈ g.parts F → g.Authorized F p d S U R := by
    by_cases hu : U ∈ g.parts F
    · by_cases hn : (S ∩ U).Nonempty
      · obtain ⟨R,hr,a,ha,hb⟩ := (h _ hu).returns _ inter_subset_right hn
        exact ⟨R,hr,fun _ => ⟨fun he => (hn.ne_empty he).elim,fun _ => ⟨a,ha,hb⟩⟩⟩
      · exact ⟨∅,empty_subset _,fun _ => ⟨fun _ => rfl,fun hh => (hn hh).elim⟩⟩
    · exact ⟨∅,empty_subset _,fun hh => (hu hh).elim⟩
  choose f hf hh using one
  let T := (g.parts F).biUnion f
  refine ⟨T,?_,?_⟩
  · intro i hi
    obtain ⟨U,_,hu⟩ := mem_biUnion.mp hi
    exact g.owned_sub _ _ _ (hf _ hu)
  · intro U hu
    have he : g.partEdges F T U = f U := by
      ext i
      constructor
      · intro hi
        obtain ⟨hT,hU⟩ := mem_filter.mp hi
        obtain ⟨W,_,hw⟩ := mem_biUnion.mp hT
        have hW := (mem_filter.mp (hf W hw)).2
        rw [← hU,hW]
        exact hw
      · intro hi
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨U,hu,hi⟩,(mem_filter.mp (hf _ hi)).2⟩
    rw [he]
    exact hh _ hu

def joins (C : Finset E) (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, g.walk C x y
def connectedTo (A : Finset E) (S : Finset V) (v : V) := ∃ x ∈ S, g.walk A v x
def visited (A : Finset E) (S B : Finset V) := B.filter (g.connectedTo A S)

omit [DecidableEq V] [Fintype V] in
theorem touched_once (h : g.joins C S) (hb : g.independent (I ∪ C) B) :
    (g.visited (I ∪ C) S B).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx',a,ha,h1⟩ := mem_filter.mp hx
  obtain ⟨hy',b,hb',h2⟩ := mem_filter.mp hy
  exact hb _ hx' _ hy' (g.walk_trans h1
    (g.walk_trans (g.lift_walk (h a ha b hb') subset_union_right) (g.walk_symm h2)))

theorem owned_piece (hf : g.forest F) (ht : T ⊆ F) (hu : U ∈ g.parts F)
    (hx : x ∈ U) (hy : y ∈ U) (ha : a ∈ U)
    (he : Same (g.face F a) (g.partEdges F T U) x y) : g.walk (F \ T ∪ C) x y := by
  apply g.lift_walk _ subset_union_left
  apply g.piece hf (g.same_part hu hx hy) (g.same_part hu hx ha) ht _ he
  intro i hi hh
  exact mem_filter.mpr ⟨hi,(g.block_eq.mpr hh).trans ((g.eq_of_in_part hu a).mp ha).symm⟩

theorem outside (hf : g.forest F) (ht : T ⊆ F) (hu : U ∈ g.parts F)
    (hb : g.independent (F \ T ∪ C) B) (ha : a ∈ U) (S : Finset V) :
    Untouched (g.face F a) (g.partEdges F T U) (S ∩ U)
      ((B ∩ U) \ (g.visited (F \ T ∪ C) S B ∩ U)) := by
  constructor
  · intro x hx y hy he
    obtain ⟨h1,h2⟩ := mem_inter.mp (mem_sdiff.mp hx).1
    obtain ⟨h3,h4⟩ := mem_inter.mp (mem_sdiff.mp hy).1
    exact hb _ h1 _ h3 (g.owned_piece hf ht hu h2 h4 ha he)
  · intro x hx y hy he
    obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
    obtain ⟨h1,h2⟩ := mem_inter.mp hx'
    obtain ⟨h3,h4⟩ := mem_inter.mp hy
    exact hn (mem_inter.mpr ⟨mem_filter.mpr ⟨h1,y,h3,g.owned_piece hf ht hu h2 h4 ha he⟩,h2⟩)

end
end R67.Net
