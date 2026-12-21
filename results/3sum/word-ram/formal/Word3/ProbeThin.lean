import Word3.ProbeBudget

/-! Deleting records leaves the same address design. Unsupported or
signed-zero records need not be deleted for the estimates. -/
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

open Phys

def Lanes.trim {α S F D Y : Type} (P : Lanes α S F D Y) (X Y' Z : Finset α) :=
  { P with left := X, right := Y', target := Z }

variable {X Y' Z : Finset α}

theorem packet_subset (hx : X ⊆ L.left) (hy : Y' ⊆ L.right) (hz : Z ⊆ L.target)
    (s : Pass b I d) :
    passEvents b R g (L.trim X Y' Z) s ⊆ passEvents b R g L s := by
  intro e he
  obtain ⟨hh,ha,hk⟩ := (return_iff _ _ _ _ _).mp he
  obtain ⟨hc,hu,hf,hq⟩ := (hit_iff _ _ _ _ _).mp hh
  exact (return_iff _ _ _ _ _).mpr
    ⟨(hit_iff _ _ _ _ _).mpr ⟨hz hc,hy hu,hf,hq⟩,hx ha,hk⟩

theorem byLevel_subset (hx : X ⊆ L.left) (hy : Y' ⊆ L.right) (hz : Z ⊆ L.target)
    (hj : j ≤ ell p d) :
    byLevel b R (L.trim X Y' Z) hj ⊆ byLevel b R L hj := by
  intro e he
  obtain ⟨hg,hh⟩ := (byLevel_mem _ _ _ _ _).mp he
  exact (byLevel_mem b R L hj e).mpr ⟨hg,packet_subset b R e.1 L hx hy hz e.2.1 hh⟩

variable [DecidableEq α]
   (r : Codec (Direct p d × Phys.Inter I G))
   (l : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) Y))


theorem W_mono (hx : X ⊆ L.left) (hy : Y' ⊆ L.right) (hz : Z ⊆ L.target)
    (hj : j ≤ ell p d) :
    W b R (L.trim X Y' Z) r l hj ≤ W b R L r l hj := by
  rw [W_exact,W_exact]
  exact card_le_card (byLevel_subset b R L hx hy hz hj)

omit [DecidableEq α] [DecidableEq T] [DecidableEq Y] in
theorem peak (s : Pass b I d) :
    storage L (adapter p b s.2.1 R g s.2.2) g r l ≤
      widthWork r.width l.width *
        (2 + L.right.card + L.left.card * 2^(ell p d + 313664*k*Fintype.card I)) := by
  obtain ⟨h1,h2⟩ := storage_bound L (adapter p b s.2.1 R g s.2.2) g r l
  refine (h1.trans h2).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
  rw [←ticket_rows]
  exact tickets_max b R g s.2.2 L

end Word3.Probe
