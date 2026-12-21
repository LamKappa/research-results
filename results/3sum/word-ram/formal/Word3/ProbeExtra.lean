import Word3.ProbeShifted

/-! Exact signed extra terms in the dense batch, indexed by displacements
and original rows. The right operand is zero outside its digit interval. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {α G T H A J I Y : Type} {k d j : ℕ}
  [Fintype G] [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  [Fintype I] [DecidableEq I] [AddCommGroup Y] [DecidableEq Y]
  (b : Block G T H (A × J) A k) (ids : I → Fin b.batches)
  (R : Rows I (ell p d) k) (g : Name p d) (t : I → Tag k)
  (L : Lanes α (Direct p d) (Hi I H A) (Band I T J) Y)
  (τ : Origin d)

open Offers

theorem sum_other {n : ℕ} (h : j ≤ n) (ξ : Binary n) (f : Binary j → ℤ) :
    (∑ u ∈ univ.erase (front h ξ), f u) = ∑ v ∈ moves h, f (front h (ξ+v)) := by
  refine sum_bij' (fun u _ => ξ + splice h (back h ξ) u)
    (fun v _ => front h (ξ+v)) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simpa only [splice_parts] using
      displacement_mem h (back h ξ) (front h ξ) u (mem_erase.mp hu).1
  · intro v hv
    exact mem_erase.mpr ⟨(move_parts h ξ v hv).2,mem_univ _⟩
  · intro u _
    rw [←add_assoc,twice,zero_add,front_splice]
  · intro v hv
    rw [moved_name h ξ v hv,←add_assoc,twice,zero_add]
  · intro u _
    rw [←add_assoc,twice,zero_add,front_splice]

variable [Fintype Y]

def denseExtras (B : Serial p b) (hj : j ≤ ell p d) (fa fb : α → ℤ)
    (ξ : Name p d) (e : Direct p d) (z : I → Mark G k) (c : α) : ℤ :=
  extras (Post.active B)
    (Post.leftBank (mass L.left L.x fa e) (offsets b ids))
    (fun v u => Post.rightBank (rightTable L.right L.y fb e τ hj (back hj ξ) u)
      (offsets b ids) v)
    (shift R hj (back hj ξ)) (Post.heads p b z) (Post.slots B z) (Post.labels b z)
    (L.z c).2.2 (front hj ξ)

omit [DecidableEq A] in
theorem dense_indexed (B : Serial p b) (hj : j ≤ ell p d) (fa fb : α → ℤ)
    (ξ : Name p d) (e : Direct p d) (z : I → Mark G k) (c : α) (hz : Phys.Active p b z) :
    denseExtras b ids R L τ B hj fa fb ξ e z c =
    ∑ g ∈ moves hj, ∑ a ∈ L.left, ∑ u ∈ L.right,
      if Term b ids R g L τ ξ e z c a u then fa a * fb u else 0 := by
  unfold denseExtras extras
  rw [sum_other hj ξ]
  apply sum_congr rfl
  intro v hv
  rw [Offers.component,shift_move hj R ξ v hv (Post.labels b z)]
  let y := rightTable L.right L.y fb e τ hj (back hj ξ) (front hj (ξ+v))
  rw [Phys.advance_line p b ids R v B z hz _ y]
  unfold y rightTable
  rw [moved_name hj ξ v hv]
  by_cases hn : Phys.Active p b (Phys.advance b R v z)
  · rw [ite_eq_left hn]
    by_cases h : Valid p τ (ξ+v)
    · rw [ite_eq_left h]
      dsimp only
      have hh := slot_records L fa fb
        (e,Phys.first (Phys.entries p b ids (Phys.advance b R v z)))
        (right e (dig p τ (ξ+v)), -Phys.snd (Phys.entries p b ids (Phys.advance b R v z)))
        (Phys.row (Phys.entries p b ids (Phys.advance b R v z))).2 (L.z c).2.2
      simpa only [Term,h,hn,true_and] using hh
    · simp [Term,h,slot,tailSum]
  · simp [Term,hn]

end Word3.Probe
