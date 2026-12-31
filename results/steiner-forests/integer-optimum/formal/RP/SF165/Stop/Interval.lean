import RP.SF165.Stop.Protected
import RP.SF165.Stop.Qualify
import RP.SF165.Stop.Suffix

/-! The terminal height of each single-point double cut is the true
second prize. Qualification can neither restart nor end prematurely. -/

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

def emptyAt (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (w : E → ℚ) (m : Mesh) (n : ℕ) (x : V) :=
  (sheet g F K p a w m (g.block F x)).blank x n

def ownVac (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (w : E → ℚ) (m : Mesh) (n : ℕ) (U : Finset V) :=
  (p (a U).u ≤ m.time n ∧ m.time n < (a U).b p U) ∧
    (sheet g F K p a w m U).blank (a U).u n

def owned (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (w : E → ℚ) (m : Mesh) (n : ℕ) :=
  (g.parts F).filter (ownVac g F K p a w m n)

variable (h : Field g N F K p rank a t o w m)
include h

omit h in
theorem below_second (_hu : U ∈ g.parts F) (hv : v ∈ U) (hn : v ≠ (a U).v) :
    p v ≤ (a U).b p U := le_peak _ (mem_erase.mpr ⟨hn,hv⟩)

theorem second_mesh (hu : U ∈ g.parts F) : m.fits ((a U).b p U) := by
  rcases (peak_nn p U).eq_or_lt with hz|hp
  · have he := le_antisymm ((h.b_cap hu).trans_eq hz.symm) (h.b_nn hu)
    rw [he]
    exact ⟨R67.OnGrid.zero _,m.nonnegative _⟩
  rw [← (h.second_named hu hp).2.1]
  exact h.heights _

theorem owner_double (hu : U ∈ g.parts F) :
    2*m.duration (fun n => ownVac g F K p a w m n U) ≤
      (a U).b p U - min ((a U).b p U) (p (a U).u) := by
  let P (n) := p (a U).u ≤ m.time n ∧ m.time n < (a U).b p U
  have he : m.duration P = (a U).b p U - min ((a U).b p U) (p (a U).u) := by
    rw [show m.duration P = _ from Mesh.window (h.heights _) (second_mesh h hu)
      (h.nn _) (h.b_nn hu)]
    rcases le_total ((a U).b p U) (p (a U).u) with hx|hx
    · rw [min_eq_left hx,max_eq_left (sub_nonpos.mpr hx),sub_self]
    rw [min_eq_right hx,max_eq_right (sub_nonneg.mpr hx)]
  rw [← he]
  apply Cut.Scan.suffix (P:=P) (h.frozen hu).sound (second_mesh h hu) (x:=(a U).u)
    (fun _ hv hn => below_second hu hv hn)
  · intro i hi
    have hp : 0 < peak p U := (m.nonnegative i).trans_lt (hi.2.trans_le (h.b_cap hu))
    have hw := h.second_named hu hp
    exact ⟨(mem_erase.mp hw.2.2.1).2,hi.2,hw.2.1.ge.trans (h.grant hu hp)⟩
  exact fun _ hi _ hh ht => ⟨hi.1.trans (m.rising.monotone hh),ht⟩

variable [QCode V]
def exceptional (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (w : E → ℚ) (m : Mesh) (n : ℕ) :=
  (availableAt g F K p a m n).filter (emptyAt g F K p a w m n)

set_option maxHeartbeats 850000 in
theorem portal_double (x : V) :
    2*m.duration (fun n => x ∈ exceptional g F K p a w m n) ≤
      m.duration (fun n => x ∈ availableAt g F K p a m n) := by
  have hu := g.mem_parts F x
  simp only [exceptional,mem_filter,emptyAt]
  refine Cut.Scan.suffix (a:=sheet g F K p a w m (g.block F x)) (x:=x)
    (b:=(a (g.block F x)).b p (g.block F x)) (P:=fun n => x ∈ availableAt g F K p a m n)
    (h.frozen hu).sound (second_mesh h hu) (fun _ hv hn => below_second hu hv hn) ?_ ?_
  · intro n hn
    have he := (mem_filter.mp (mem_filter.mp hn).1).2
    exact ⟨g.block_self _ _,he.trans_eq (uncapped h hn),earned h hn⟩
  exact fun _ hn _ hl ht => persists h hn hl ht

end Layer

end
end R65.Stop
