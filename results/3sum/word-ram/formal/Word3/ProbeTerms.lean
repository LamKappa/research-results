import Word3.ProbeReceive

/-! Record tests for true alternative direct names. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit Orbit.Shifts Finset
open scoped Classical

section
variable {α S F D Y : Type} [AddCommGroup D] [AddCommGroup Y]

def Indexed (L : Lanes α S F D Y) (x y : S × F) (d : D) (w : Y) (a b : α) : Prop :=
    (L.x a).1 = x ∧ (L.y b).1 = y ∧
      (L.x a).2.1 + (L.y b).2.1 = d ∧ (L.x a).2.2 + (L.y b).2.2 = w

end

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

def Term (ξ : Name p d) (e : Direct p d) (z : I → Mark G k) (c a u : α) : Prop :=
  let q := Phys.advance b R g z
  let v := Phys.entries p b ids q
  Valid p τ (ξ+g) ∧ Phys.Active p b q ∧
    Indexed L (e, Phys.first v) (right e (dig p τ (ξ+g)), -Phys.snd v)
       (Phys.row v).2 (L.z c).2.2 a u

end Word3.Probe
