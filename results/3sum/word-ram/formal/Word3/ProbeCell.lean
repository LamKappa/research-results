import Word3.ProbeCorrect

/-! End of the correction path. The seed is exactly the dense merged
output for each registered request. The conclusion is a sum over the
input records of the same lane, with signs and empty sums preserved. -/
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

open Phys
variable [DecidableEq α]
   (r : Codec (Direct p d × Inter I G))
   (l : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) Y))
   (fa fb : α → ℤ)

variable [Fintype Y]

def Cell (c : α) (e : Direct p d) (f : Hi I H A) : ℤ :=
  ∑ a ∈ L.left, ∑ u ∈ L.right,
    if (L.x a).1 = (e,f) ∧ L.x a + L.y u = L.z c then fa a * fb u else 0

def Seeded (B : Serial p b) (hj : j ≤ ell p d) (buf : Buffer α p d I H A) : Prop :=
  ∀ c ∈ L.target, ∀ e f, ∃ (is : I → Fin b.batches) (z : I → Mark G k),
    let d := (L.z c).1.1 + (L.z c).1.1 - e
    At p b (frame (L.z c).1.2 (L.z c).2.1 f) is z ∧
    buf (c,e,f) = merged b is R L (origin d) fa fb B hj (nameOf d) e z c

omit [Fintype I] [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq H]
    [DecidableEq J] [DecidableEq T] [DecidableEq A] [DecidableEq I]
    [DecidableEq α] [Fintype Y] [DecidableEq Y] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J] in
theorem idx_iff (a u c : α) (e : Direct p d) (f : Hi I H A) :
    Indexed L (e,f) ((L.z c).1.1-e,(L.z c).1.2-f) (L.z c).2.1 (L.z c).2.2 a u ↔
    (L.x a).1 = (e,f) ∧ L.x a + L.y u = L.z c := by
  unfold Indexed
  by_cases hx : (L.x a).1 = (e,f)
  · have he : ((L.z c).1.1-e,(L.z c).1.2-f) = (L.z c).1 - (L.x a).1 := by rw [hx];rfl
    rw [he,eq_sub_iff_add_eq']
    exact ⟨fun h => ⟨hx,Prod.ext h.2.1 (Prod.ext h.2.2.1 h.2.2.2)⟩,
      fun h => ⟨hx,congrArg Prod.fst h.2,congrArg (fun q => q.2.1) h.2,
        congrArg (fun q => q.2.2) h.2⟩⟩
  · simp only [hx,false_and]

theorem all_cells (B : Serial p b) (hj : j ≤ ell p d) (hb : Certified p b) (hp : 4 < p)
    (buf : Buffer α p d I H A) (hs : Seeded b R L fa fb B hj buf) :
    ∀ c ∈ L.target, ∀ e f, adjust b R L r l fa fb hj buf (c,e,f) = Cell L fa fb c e f := by
  intro c hc e f
  obtain ⟨u,z,hu,hz⟩ := hs c hc e f
  let d₀ := (L.z c).1.1 + (L.z c).1.1 - e
  have h₀ : firstDirect (origin d₀) (L.z c).1.1 (nameOf d₀) = e := by
    rw [firstDirect,dig_name]
    unfold d₀
    abel
  rw [adjusted b u R L (origin d₀) r l fa fb B hj hb hp hc hu (valid_name d₀) h₀ buf hz]
  have hh := slot_records L fa fb (e,f) ((L.z c).1.1-e,(L.z c).1.2-f) (L.z c).2.1 (L.z c).2.2
  simpa only [Cell,idx_iff] using hh

end Word3.Probe
