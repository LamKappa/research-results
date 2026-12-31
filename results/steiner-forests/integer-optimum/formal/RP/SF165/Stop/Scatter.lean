import RP.SF165.Stop.AtLayer
import RP.SF165.Stop.Champions
import RP.SF165.Stop.LeafUnit

/-! Distinct local positions can be counted either as cells of the
physical merged forest or as nodes of the laminar trace tree. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

namespace Layer

theorem sum_spread (hr : R ⊆ F) (g : Net V E D) (S : Finset V) :
    (∑ U ∈ g.parts F, g.spread R (S ∩ U)) = g.spread R S := by
  let H (U : Finset V) := (S ∩ U).image (g.block R)
  have he : (g.parts F).biUnion H = S.image (g.block R) := by
    ext U
    constructor
    · intro hx
      obtain ⟨W,_,hw⟩ := mem_biUnion.mp hx
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hw
      exact mem_image_of_mem _ (mem_inter.mp hx').1
    intro hx
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨_,g.mem_parts F x,
      mem_image_of_mem _ (mem_inter.mpr ⟨hx',g.block_self _ _⟩)⟩
  have hd : Set.PairwiseDisjoint (↑(g.parts F) : Set (Finset V)) H := by
    intro U hu W hw he
    apply disjoint_left.mpr
    intro A h₁ h₂
    obtain ⟨x,hx,hh⟩ := mem_image.mp h₁
    obtain ⟨y,hy,h'⟩ := mem_image.mp h₂
    have h₀ := g.block_eq.mpr (g.lift_walk (g.block_eq.mp (hh.trans h'.symm)) hr)
    exact he (((g.eq_of_in_part hu x).mp (mem_inter.mp hx).2).trans
      (h₀.trans ((g.eq_of_in_part hw y).mp (mem_inter.mp hy).2).symm))
  exact (card_biUnion hd).symm.trans (congrArg card he)

theorem by_cells (g : Net V E D) (R : Finset E) (S : Finset V) (f : V → Finset V)
    (h : ∀ x ∈ S, ∀ y ∈ S, g.walk R x y ↔ f x = f y) :
    (S.image f).card = g.spread R S := by
  obtain ⟨B,hb,hi,he⟩ := g.separated R S
  have hinj : Set.InjOn f B := fun _ hx _ hy hh =>
    hi _ hx _ hy ((h _ (hb hx) _ (hb hy)).mpr hh)
  have hsurj : (B.image (g.block R)) = S.image (g.block R) :=
    eq_of_subset_of_card_le (image_mono _ hb) (by rw [g.independent_card hi,he];exact le_rfl)
  rw [← he,← card_image_of_injOn hinj]
  apply congrArg card
  refine Subset.antisymm ?_ (image_mono _ hb)
  intro A ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  have hm : g.block R x ∈ B.image (g.block R) := by
    rw [hsurj];exact mem_image_of_mem _ hx
  obtain ⟨y,hy,he'⟩ := mem_image.mp hm
  exact mem_image.mpr ⟨y,hy,(h _ (hb hy) _ hx).mp (g.block_eq.mp he')⟩

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem in_winners (s : E → Finset V) (F : Finset E) (P : Finset V)
    (f : Cut.Preference V) (x : V) :
    x ∈ f.winners s F P ↔ x ∈ P ∧ ∀ y ∈ P, Same s F x y → f.key y ≤ f.key x :=
  mem_filter

variable (h : Field g N F K p rank a t o w m)
include h

theorem count_positions (hu : U ∈ g.parts F) (hs : S ⊆ U)
    (ht : S ⊆ (sheet g F K p a w m U).shown n) :
    (S.image (Cut.pos ((sheet g F K p a w m U).shape n))).card =
      g.spread (merged g F K p a w m n) S := by
  apply by_cells
  intro x hx y hy
  have he := inside h hu (hs hx) (hs hy) n
  have hn := (h.frozen hu).sound.nested.sub
    (show (sheet g F K p a w m U).cuts n ⊆ _ from live_sub _ _)
  refine ⟨fun hw => Cut.pos_of_same hn (ht hx) (ht hy)
    (he.mp (g.lift_walk hw subset_union_left)),fun hx' => ?_⟩
  exact real_same h hu (hs hx) (hs hy) (he.mpr (Cut.same_of_pos hn (ht hx) (ht hy) hx'))

theorem local_count (hu : U ∈ g.parts F) (f : Cut.Preference V) (n : ℕ) :
    ((sheet g F K p a w m U).occupied f n).card =
    g.spread (merged g F K p a w m n) (liveAt p m n ∩ U) := by
  let c := sheet g F K p a w m U
  have hsame : best g (merged g F K p a w m n) f (liveAt p m n ∩ U) = c.occupied f n := by
    have ha (x) : x ∈ liveAt p m n ∩ U ↔ x ∈ c.active n := by
      rw [mem_inter,now,Cut.Scan.live_iff]
      exact and_comm
    have hx (x) (hx : x ∈ U) (y) (hy : y ∈ U) :
        g.walk (merged g F K p a w m n) x y ↔ Same c.side (c.cuts n) x y := by
      rw [← inside h hu hx hy n]
      exact ⟨fun hw => g.lift_walk hw subset_union_left,real_same h hu hx hy⟩
    ext x
    rw [best,Cut.Scan.occupied,in_winners,mem_filter]
    constructor
    · rintro ⟨hxm,h₁⟩
      refine ⟨(ha _).mp hxm,?_⟩
      intro y hy hh
      exact h₁ y ((ha _).mpr hy) ((hx x (mem_inter.mp hxm).2 y
        (Cut.Scan.live_iff.mp hy).1).mpr hh)
    rintro ⟨hxm,h₁⟩
    refine ⟨(ha _).mpr hxm,?_⟩
    intro y hy hh
    exact h₁ y ((ha _).mp hy) ((hx x (Cut.Scan.live_iff.mp hxm).1 y
      (mem_inter.mp hy).2).mp hh)
  rw [← best_size g _ f _,hsame]

end Layer

end
end R65.Stop
