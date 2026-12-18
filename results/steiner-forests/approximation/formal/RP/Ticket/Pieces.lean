import RP.Ticket.Screen
namespace Tickets
open Finset
variable {I : Type} [DecidableEq I] [QCode I]
    {F : Fam I} {A X C Y : Finset I} {z : Stage I} {k m : ℕ}

def pick (F : Fam I) := F.serial.headD ∅

omit [DecidableEq I] in
theorem pick_in (h : F.Nonempty) : pick F ∈ F := by
  rw [← mem_serial]
  unfold pick
  cases e : F.serial with
  | nil =>
    exact (h.ne_empty (serial_eq_nil.mp e)).elim
  | cons x l => simp

namespace Stage

def cores (z : Stage I) (k : ℕ) : Fam I :=
  (z.held.biUnion z.bank).filter fun C => C.Nonempty ∧ C.card ≤ k

def lifts (z : Stage I) (F : Fam I) (C : Finset I) :=
  pick (F.filter fun X => C ⊆ X ∧ ∀ i ∈ X \ C, i ∉ z.held)

def options (z : Stage I) (k : ℕ) (X : Finset I) :=
  (z.cores k).filter fun C => C ⊆ X

def residual (z : Stage I) (k : ℕ) (X : Finset I) :=
  X \ pick (z.options k X)

def right (z : Stage I) (F : Fam I) (k : ℕ) :=
  (F.filter fun X => (z.options k X).Nonempty).image (z.residual k)

def owner (z : Stage I) (F : Fam I) (k : ℕ) (Y : Finset I) :=
  pick (F.filter fun X => (z.options k X).Nonempty ∧ z.residual k X=Y)

omit [QCode I] in
theorem small (z : Stage I) (k : ℕ) : bounded (z.cores k) k :=
  fun _ hc => (mem_filter.mp hc).2.2

theorem real (hz : Good A F z m) (hc : C ∈ z.cores k) :
    z.lifts F C ∈ F ∧ C ⊆ z.lifts F C ∧ ∀ i ∈ z.lifts F C \ C, i ∉ z.held := by
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp (mem_filter.mp hc).1
  obtain ⟨X,hX,hc,hj⟩ := hz.found _ hi _ h
  exact mem_filter.mp (pick_in ⟨X,mem_filter.mpr ⟨hX,hc,hj⟩⟩)

theorem rule (h : (z.options k X).Nonempty) :
    pick (z.options k X) ∈ z.cores k ∧ pick (z.options k X) ⊆ X :=
  mem_filter.mp (pick_in h)

theorem owner_spec (hy : Y ∈ z.right F k) :
    z.owner F k Y ∈ F ∧ (z.options k (z.owner F k Y)).Nonempty ∧
    z.residual k (z.owner F k Y) = Y := by
  obtain ⟨X,hl,hx⟩ := mem_image.mp hy
  obtain ⟨hx',ho⟩ := mem_filter.mp hl
  exact mem_filter.mp (pick_in ⟨X,mem_filter.mpr ⟨hx',ho,hx⟩⟩)

theorem smaller (hb : bounded F (k+1)) :
    bounded (z.right F k) k := by
  intro Y hy
  obtain ⟨X,ho,rfl⟩ := mem_image.mp hy
  obtain ⟨hX,hs⟩ := mem_filter.mp ho
  have h0 := rule hs
  have h1 := card_pos.mpr (mem_filter.mp h0.1).2.1
  have h2 := card_sdiff_add_card_eq_card h0.2
  have h3 := hb X hX
  unfold residual
  omega

end Stage
end Tickets
