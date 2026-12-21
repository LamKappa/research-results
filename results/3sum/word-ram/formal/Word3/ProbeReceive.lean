import Word3.ProbePhysical

/-! The output cell uses the first covering offset, and exactly the
provider installed at that offset. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe.Phys
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {G T H A J I : Type} {k n : ℕ}
  [Fintype G] [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  (b : Block G T H (A × J) A k) (ids : I → Fin b.batches)
  (R : Rows I n k) (g : Binary n) (t : I → Tag k)

def Active (z : I → Mark G k) := ∀ i, provider p b (z i)

theorem at_unique (x : Tape I T H A J) (ids' : I → Fin b.batches)
    {z z' : I → Mark G k} (h : At p b x ids z) (h' : At p b x ids' z')
    (hb : Certified p b) : ids = ids' ∧ z = z' := by
  have he : ids = ids' := funext fun i =>
    (first_receiver p b hb (x i)).unique (h i).1 (h' i).1
  subst ids'
  exact ⟨rfl,funext fun i => provider_unique p b _ _ _ (h i).2.1 (h' i).2.1
    ((h i).2.2.trans (h' i).2.2.symm)⟩

theorem at_exists (x : Tape I T H A J) (hb : Certified p b) :
    ∃! a : (I → Fin b.batches) × (I → Mark G k), At p b x a.1 a.2 := by
  obtain ⟨u,hu⟩ := (product_receivers p b hb x).exists
  obtain ⟨z,hz⟩ := ((product_providers p b u x).mp (fun i => (hu i).1)).exists
  have hs : At p b x u z := fun i => ⟨hu i,hz i⟩
  refine ⟨(u,z),hs,?_⟩
  rintro ⟨u',z'⟩ he
  exact Prod.ext (at_unique p b u' x u he hs hb).1 (at_unique p b u' x u he hs hb).2

omit [Fintype T] in
theorem at_active {x : Tape I T H A J} {z : I → Mark G k} (h : At p b x ids z) :
    Active p b z := fun i => (h i).2.1

omit [Fintype T] in
theorem at_entries {x : Tape I T H A J} {z : I → Mark G k} (h : At p b x ids z) :
    entries p b ids z = x := funext fun i => (h i).2.2

omit [Fintype G] [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
    [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T] [AddCommGroup T] [AddCommGroup J] in
theorem frame_parts (x : Row I T H A J) (e : Hi I H A) :
    row (frame x.1 x.2 e) = x ∧ first (frame x.1 x.2 e) = e ∧
      snd (frame x.1 x.2 e) = e-x.1 := by
  refine ⟨rfl,?_,rfl⟩
  change x.1 + (e - x.1) = e
  rw [add_sub_cancel]

omit [Fintype T] in
theorem at_parts {x : Row I T H A J} {e : Hi I H A} {z : I → Mark G k}
    (h : At p b (frame x.1 x.2 e) ids z) :
    row (entries p b ids z) = x ∧ first (entries p b ids z) = e ∧
      snd (entries p b ids z) = e-x.1 := by
  rw [at_entries p b ids h]
  exact frame_parts x e

end Word3.Probe.Phys
