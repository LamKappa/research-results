import RP.SF165.Stop.State
import RP.SF165.Stop.Slots

/-! Trial transition for one genuine batch. A lower cap is recorded only
on a claimed fresh point. The award of an entire old class is restored
when its sole key is claimed. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [QCode V] {p q : V → ℚ} {x y : V}


namespace Domain
variable {d : Domain V E D} {s : State V E} {t : ℕ}
    {L : List (Contract V E)} {w : Contract V E}

def seen (L : List (Contract V E)) := Units.covered (fun w => w.1.2) L

def load (L : List (Contract V E)) := Units.covered (fun w => w.1.1.toLeft) L

def relate (L : List (Contract V E)) :=
  Units.covered (fun w => w.1.2 ×ˢ w.1.2) L

def caps (p : V → ℚ) (L : List (Contract V E)) (v : V) :=
  insert (p v) (((L.filter fun w => decide (v ∈ w.1.2)).map fun w => w.2.2).toFinset)

def chosen (p : V → ℚ) (L : List (Contract V E)) (v : V) :=
  (caps p L v).min' (insert_nonempty _ _)

def updated (d : Domain V E D) (s : State V E) (L : List (Contract V E)) (v : V) :=
  if v ∈ s.1.2 then
    if d.who s v ∈ seen L then d.p v else s.2.2 v
  else chosen d.p L v

def applyBatch (d : Domain V E D) (s : State V E) (L : List (Contract V E)) : State V E :=
  ((s.1.1 ∪ load L,s.1.2 ∪ seen L),s.2.1 ∪ relate L,d.updated s L)

def Works (d : Domain V E D) (s : State V E) (t : ℕ) (L : List (Contract V E)) :=
  ∀ w ∈ L, (d.shop t s).Valid d.net (d.menu s) w

omit [Fintype V] [QCode V] [DecidableEq E] in
theorem priced (p : V → ℚ) (L : List (Contract V E)) (v : V) :
    chosen p L v ≤ p v := min'_le _ _ (mem_insert_self _ _)

omit [Fintype V] [QCode V] [DecidableEq E] in
theorem priced_by (p : V → ℚ) (hw : w ∈ L) (hx : x ∈ w.1.2) :
    chosen p L x ≤ w.2.2 := by
  apply min'_le
  exact mem_insert_of_mem (List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨hw,decide_eq_true hx⟩,rfl⟩))

omit [Fintype V] [QCode V] [DecidableEq E] in
theorem discounted (hp : chosen p L x < p x) :
    ∃ w ∈ L, x ∈ w.1.2 ∧ chosen p L x = w.2.2 := by
  have hh : chosen p L x ∈ caps p L x := min'_mem ..
  have hh' := (mem_insert.mp hh).resolve_left hp.ne
  obtain ⟨w,hw,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hh')
  exact ⟨w,(List.mem_filter.mp hw).1,of_decide_eq_true (List.mem_filter.mp hw).2,he.symm⟩

omit [Fintype V] [QCode V] [DecidableEq E] in
theorem unchanged (hx : x ∉ seen L) (p : V → ℚ) : chosen p L x = p x := by
  apply le_antisymm (priced ..)
  by_contra! hn
  obtain ⟨w,hw,hx',_⟩ := discounted hn
  exact hx (Units.in_covered.mpr ⟨w,hw,hx'⟩)

theorem physical (hs : d.Sound s) (hL : d.Works s t L)
    (hw : w ∈ L) (he : d.net.walk w.1.1 x y) :
    d.g.walk (s.1.1 ∪ load L) x y := by
  apply d.g.walk_iff_cut.mpr
  intro a ha
  obtain ⟨ho,hn⟩ := d.g.closed_union.mp ha
  apply d.net.walk_const he
  rintro (e|e) h
  · exact hn _ (Units.in_covered.mpr ⟨w,hw,mem_toLeft.mpr h⟩)
  exact d.g.walk_const (hs.connects e (inr_mem_disjSum.mp ((hL w hw).items h))) ho

omit [DecidableEq E] in
theorem roots_renew (d : Domain V E D) (s : State V E) (L : List (Contract V E)) :
    ∀ x ∈ s.1.2, d.who s x ∈ seen L → d.updated s L x = d.p x := by
  intro x hx h
  rw [updated,ite_eq_left hx,ite_eq_left h]

end Domain

end
end R65.Stop
