import Word3.ProbePass
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Counted event identities. For analysis the tagged index set records
every emitted return including failed extensions. The algorithm computes
its size directly from the two directories. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {α G T H A J I Y : Type} {k d j : ℕ}
  [Fintype G] [DecidableEq G]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  [Fintype I] [DecidableEq I] [AddCommGroup Y] [DecidableEq Y]
  (b : Block G T H (A × J) A k) (ids : I → Fin b.batches)
  (R : Rows I (ell p d) k) (g : Name p d) (t : I → Tag k)
  (L : Lanes α (Direct p d) (Hi I H A) (Band I T J) Y)
  (τ : Origin d)

abbrev Level (p d : ℕ) := Fin (ell p d + 1)

abbrev Event (b : Block G T H (A × J) A k) (R : Rows I (ell p d) k) (α : Type) :=
  Σ v : Name p d, Σ s : Pass b I d, Packet b.design R v s.2.2 α

def passEvents (s : Pass b I d) :=
  returned b s.2.1 R g s.2.2 L s.1

def byLevel (hj : j ≤ ell p d) : Finset (Event b R α) :=
  (moves hj).sigma fun v => univ.sigma (passEvents b R v L)

def events :=
  (univ : Finset (Level p d)).sigma fun j => byLevel b R L (Nat.le_of_lt_succ j.isLt)

def eventLeft (e : Event b R α) : α := e.2.2.2.1
def eventRight (e : Event b R α) : α := e.2.2.1.2
def eventTarget (e : Event b R α) : α := e.2.2.1.1.1

theorem byLevel_mem (hj : j ≤ ell p d) (e : Event b R α) :
    e ∈ byLevel b R L hj ↔
      e.1 ∈ moves hj ∧ e.2.2 ∈ passEvents b R e.1 L e.2.1 := by
  simp [byLevel]

theorem events_mem (e : Σ _ : Level p d, Event b R α) :
    e ∈ events b R L ↔ e.2 ∈ byLevel b R L (Nat.le_of_lt_succ e.1.isLt) := by
  simp [events]

theorem byLevel_zero (hj : 0 ≤ ell p d) : byLevel b R L hj = ∅ := by
  simp [byLevel,moves_zero]

theorem event_nonzero (hp : 4 < p) (hj : j ≤ ell p d) {e : Event b R α}
    (he : e ∈ byLevel b R L hj) :
    (L.x (eventLeft b R e)).1.1 + (L.y (eventRight b R e)).1.1 ≠
    (L.z (eventTarget b R e)).1.1 := by
  obtain ⟨hg,hr⟩ := (byLevel_mem b R L hj e).mp he
  have hn : e.1 ≠ 0 := fun h => zero_notMem_moves hj (h ▸ hg)
  exact nonzero _ _ _ _ hp hn _ hr

variable [DecidableEq α]
   (r : Codec (Direct p d × Phys.Inter I G))
   (l : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) Y))
   (fa fb : α → ℤ)

def readPass (s : Pass b I d) :=
  countOnly L (Phys.adapter p b s.2.1 R g s.2.2) s.1 g r l

def W (hj : j ≤ ell p d) := ∑ v ∈ moves hj, ∑ s, readPass b R v L r l s

theorem readPass_exact (s : Pass b I d) :
    readPass b R g L r l s = (passEvents b R g L s).card :=
  count_eq L (Phys.adapter p b s.2.1 R g s.2.2) s.1 g r l

theorem W_exact (hj : j ≤ ell p d) :
    W b R L r l hj = (byLevel b R L hj).card := by
  simp only [W,byLevel,card_sigma,readPass_exact]

theorem level_count (u : Level p d) :
    ((events b R L).filter fun e => e.1 = u).card =
      W b R L r l (Nat.le_of_lt_succ u.isLt) := by
  rw [W_exact,card_filter,events,sum_sigma]
  rw [Fintype.sum_eq_single u]
  · simp
  · intro j h
    simp [h]

end Word3.Probe
