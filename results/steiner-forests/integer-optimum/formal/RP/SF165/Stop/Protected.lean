import RP.SF165.Stop.Corridor
import RP.SF165.Stop.Double

/-! A protected two-position owner cannot present a blank virtual
contact. This includes a merger at exactly the lower boundary of the
first positive private interval. -/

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

variable (h : Field g N F K p rank a t o w m)
include h

theorem cheap_bound (he : e ∈ present g K m n) : g.cost e ≤ m.time n := by
  obtain ⟨hk,ht⟩ := mem_filter.mp he
  have hq := (h.tolls _ hk).1
  rw [h.temporary _ hk] at hq
  exact (Mesh.floor hq).mp ht

theorem multiseat (hu : U ∈ g.parts F)
    (he : ((sheet g F K p a w m U).cuts n).Nonempty) :
    m.time n < (a U).b p U := by
  obtain ⟨e,he⟩ := he
  have hc := (h.frozen hu).sound
  obtain ⟨x,hx,hxe⟩ := (Cut.Scan.both (Cut.Scan.stable hc n) he).1
  obtain ⟨h₁,h₂⟩ := Cut.Scan.live_iff.mp hx
  have hn : x ≠ (a U).v := by
    intro hx'
    subst x
    exact hc.outside e ((live_sub _ _) he) hxe
  exact h₂.trans_le (le_peak p (mem_erase.mpr ⟨hn,h₁⟩))

theorem sheltered (hs : Shelter g F K p a) (hu : U ∈ g.parts F) (hx : x ∈ U)
    (hs₀ : (a U).s ≤ m.time n) (hb : m.time n < (a U).b p U)
    (hp : m.time n < port g F K p U x) : m.time n < p x := by
  by_contra! hn
  have hz : p x ≤ (a U).s :=
    le_of_not_gt fun hh => hb.not_ge ((h.s_eq hu hx hh le_rfl (hs₀.trans_lt hb)).trans hn)
  obtain ⟨l,he⟩ := Mesh.exact_time (h.clip U hu).1 (h.owners U hu).s_nn
  obtain ⟨y,hy,hly,hxy⟩ := next_owner h hu hx (hz.trans_eq he)
    (he.ge.trans_lt (hs₀.trans_lt hp))
  obtain ⟨b,hb',hno⟩ := hs _ hu _ (g.mem_parts _ _) hy.symm
    (hs₀.trans_lt hb) (he.trans_lt hly)
  have hsub : through g F K p m l ⊆ F ∪ light g K b := by
    apply union_subset_union (filter_subset _ _)
    intro i hi
    exact mem_filter.mpr ⟨(present_sub ..) hi, (cheap_bound h hi).trans_lt (he.ge.trans_lt hb')⟩
  exact hno ⟨x,hx,y,g.block_self _ _,g.lift_walk hxy hsub⟩

theorem vacant_port (hs : Shelter g F K p a) (hu : U ∈ g.parts F) (hx : x ∈ U)
    (hp : m.time n < port g F K p U x)
    (hv : (sheet g F K p a w m U).blank x n) :
    p x ≤ m.time n ∧ m.time n < (a U).s := by
  obtain ⟨e,he,_,_,hx',hn,hq,_⟩ := hv
  have hl : p x ≤ m.time n := le_of_not_gt fun ht =>
    hn ((hq x (Cut.Scan.live_iff.mpr ⟨hx,ht⟩)).mp hx')
  exact ⟨hl,lt_of_not_ge fun h' => hl.not_gt
    (sheltered h hs hu hx h' (multiseat h hu ⟨e,he⟩) hp)⟩

end Layer

end
end R65.Stop
