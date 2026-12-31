import RP.SF165.Stop.Interval
import RP.SF165.Stop.Deficit

/-! Nonblank external ports are reserved. If a component contains no
such port, one of its blank contacts qualifies, and its suffix is charged
on that physical point alone. -/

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

def seeds (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (w : E → ℚ) (m : Mesh) (n : ℕ) :=
  (ports g F K p m n).filter fun x => ¬emptyAt g F K p a w m n x

theorem seeded (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (w : E → ℚ) (m : Mesh) (n : ℕ) :
    liveAt p m n ⊆ seeds g F K p a w m n := by
  intro x hx
  refine mem_filter.mpr ⟨live_ports g F K p m n hx,?_⟩
  rintro ⟨_,_,_,_,he,hf,hc,_⟩
  exact hf ((hc x (Cut.Scan.live_iff.mpr ⟨g.block_self _ _,now.mp hx⟩)).mp he)

theorem port_scope (hu : U ∈ g.parts F) (hx : x ∈ U) :
    x ∈ ports g F K p m n ↔ m.time n < port g F K p U x := by
  rw [ports,mem_filter,← (g.eq_of_in_part hu _).mp hx,and_iff_right (mem_univ _)]

theorem blank_scope (hu : U ∈ g.parts F) (hx : x ∈ U) :
    emptyAt g F K p a w m n x ↔ (sheet g F K p a w m U).blank x n := by
  rw [emptyAt,← (g.eq_of_in_part hu _).mp hx]

theorem port_display (hu : U ∈ g.parts F) :
    ports g F K p m n ∩ U ⊆ (sheet g F K p a w m U).shown n := by
  intro x hx
  obtain ⟨hp,hxU⟩ := mem_inter.mp hx
  exact Cut.Scan.shown_iff.mpr ⟨hxU,((port_scope hu hxU).mp hp).trans_le (le_max_left ..)⟩

variable (h : Field g N F K p rank a t o w m)
include h

theorem second_port (hx : x ∈ ports g F K p m n) (h₀ : p x ≤ m.time n) :
    ∃ y ∈ ports g F K p m n, g.block F x ≠ g.block F y ∧ g.walk (through g F K p m n) x y := by
  have hu := g.mem_parts F x
  have h1 := (mem_filter.mp hx).2
  obtain ⟨y,hy,hhigh,hw⟩ := next_owner h hu (g.block_self F x) h₀ h1
  have h2 := (lt_min_iff.mp h1).1
  have h3 : m.time n < min (peak p (g.block F x)) (peak p (g.block F y)) := lt_min h2 hhigh
  have h4 := cross_bound g F K (g.mem_parts F y) hu hy (g.block_self _ _) (g.block_self _ _)
    (g.lift_walk (g.walk_symm hw) (through_ext _ _ _ hhigh))
    (min_le_left _ _) (min_le_right _ _) h.nn
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,h3.trans_le h4⟩,hy.symm,hw⟩

theorem wide_blank (hs : Shelter g F K p a) (hx : x ∈ ports g F K p m n)
    (he : emptyAt g F K p a w m n x) :
    p x ≤ m.time n ∧ x ∈ wide g F a m n := by
  have hu := vacant_port h hs (g.mem_parts F x) (g.block_self _ _)
    (mem_filter.mp hx).2 he
  exact ⟨hu.1,mem_filter.mpr ⟨mem_univ _,hu.2⟩⟩

variable [QCode V]

theorem endpoint (hs : Shelter g F K p a) (hx : x ∈ ports g F K p m n) :
    ∃ y ∈ seeds g F K p a w m n ∪ exceptional g F K p a w m n,
      g.walk (pool g F K p a w m n) x y := by
  by_cases he : emptyAt g F K p a w m n x
  case neg => exact ⟨x,mem_union_left _ (mem_filter.mpr ⟨hx,he⟩),g.walk_self ..⟩
  obtain ⟨h0,hx'⟩ := wide_blank h hs hx he
  obtain ⟨y,hy,hne,hw⟩ := second_port h hx h0
  have ha := g.lift_walk hw (through_pool h n)
  by_cases he' : emptyAt g F K p a w m n y
  case neg => exact ⟨y,mem_union_left _ (mem_filter.mpr ⟨hy,he'⟩),ha⟩
  have hy' := (wide_blank h hs hy he').2
  have hq := g.lift_walk hw (through_view h n)
  rcases lt_or_gt_of_ne (fun ho => hne (order_inj p a ho)) with ht|ht
  · exact ⟨x,mem_union_right _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨hx',y,hy',ht,hq⟩,he⟩),g.walk_self ..⟩
  exact ⟨y,mem_union_right _ (mem_filter.mpr
      ⟨mem_filter.mpr ⟨hy',x,hx',ht,g.walk_symm hq⟩,he'⟩),ha⟩

theorem extra_ranks (hs : Shelter g F K p a) (n : ℕ) :
    g.spread (pool g F K p a w m n) (ports g F K p m n) ≤
      g.spread (pool g F K p a w m n) (seeds g F K p a w m n) +
      (exceptional g F K p a w m n).card :=
  amount_extra fun _ hx => endpoint h hs hx

end Layer

end
end R65.Stop
