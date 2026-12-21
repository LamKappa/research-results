import Word3.LinkMetadata

/-! Stored row lengths, block pointers and coefficient positions.
The caller's actual Shift k entries are read from the fixed grid
with one request for each physical coefficient. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

namespace Task
variable {x : Task p m W} {D : Device} {y : Store} {q i : ℕ}
variable {Y : Type} {E : Context Y} {π : Y → Task p m W} {a f : Y → ℕ}

theorem prefixAt (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    NatFast (ctx b W) (fun x => x.J.O) :=
  fixed (ctx b W).self (H+28)
    (fun x => by have := x.areas;simp only [Job.static,H,id_eq];omega)
    (fun _ _ h => h.1.fixed.saved.high)
    (fun x => by have := x.areas;exact (by change x.J.O ≤ x.J.tmp;omega))

theorem bandAt (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    NatFast (ctx b W) (fun x => x.J.O+x.J.total) :=
  fixed (ctx b W).self (H+29)
    (fun x => by have := x.areas;simp only [Job.static,H,id_eq];omega)
    (fun _ _ h => h.1.fixed.saved.middle)
    (fun x => by have := x.areas;exact (by change x.J.O+x.J.total ≤ x.J.tmp;omega))

theorem tailAt (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    NatFast (ctx b W) (fun x => x.J.O+2*x.J.total) :=
  fixed (ctx b W).self (H+30)
    (fun x => by have := x.areas;simp only [Job.static,H,id_eq];omega)
    (fun _ _ h => h.1.fixed.saved.tail)
    (fun x => by have := x.areas;exact (by change x.J.O+2*x.J.total ≤ x.J.tmp;omega))

theorem matrixAt (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    NatFast (ctx b W) (fun x => x.J.M) :=
  fixed (ctx b W).self (H+13)
    (fun x => by have := x.areas;simp only [Job.static,H,id_eq];omega)
    (fun _ _ h => h.1.fixed.inputs.1.matrixBase)
    (fun x => by have := x.areas;exact (by change x.J.M ≤ x.J.tmp;omega))

theorem projectionAt (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    NatFast (ctx b W) (fun x => x.J.rows) :=
  fixed (ctx b W).self (22)
    (fun x => by have := x.areas;simp only [Job.static,id_eq];omega)
    (fun _ _ h => h.1.fixed.directory.rows)
    (fun x => by have := x.areas;exact (by change x.J.rows ≤ x.J.tmp;omega))

theorem stride (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    NatFast (ctx b W) (fun x => x.J.total) :=
  fixed (ctx b W).self (23)
    (fun x => by have := x.areas;simp only [Job.static,id_eq];omega)
    (fun _ _ h => h.1.fixed.directory.stride)
    (fun x => by have := x.areas;exact (by change x.J.total ≤ x.J.tmp;omega))

theorem posA (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    NatFast (ctx b W) (fun x => x.J.positions) :=
  fixed (ctx b W).self (26)
    (fun x => by have := x.areas;simp only [Job.static,id_eq];omega)
    (fun _ _ h => h.1.fixed.directory.aPos)
    (fun x => by have := x.areas;exact (by change x.J.positions ≤ x.J.tmp;omega))

theorem posB (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    NatFast (ctx b W) (fun x => x.J.positions+x.J.n) :=
  fixed (ctx b W).self (29)
    (fun x => by have := x.areas;simp only [Job.static,id_eq];omega)
    (fun _ _ h => h.1.fixed.directory.bPos)
    (fun x => by have := x.areas;exact (by change x.J.positions+x.J.n ≤ x.J.tmp;omega))

theorem posC (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    NatFast (ctx b W) (fun x => x.J.positions+2*x.J.n) :=
  fixed (ctx b W).self (32)
    (fun x => by have := x.areas;simp only [Job.static,id_eq];omega)
    (fun _ _ h => h.1.fixed.directory.cPos)
    (fun x => by have := x.areas;exact (by change x.J.positions+2*x.J.n ≤ x.J.tmp;omega))

theorem shifts (b : Orbit.Fixed p (25*m)) (W : ℕ) :
    Schedule.Access (ctx b W) (M:=fun x => x.a) (N:=fun x => bitsPer p m x.a)
      (fun x => candidate b x.a) := by
  constructor
  intro Y E π e i hi j hj
  apply Ram.Static.decode _ (Ram.code_inj _)
  have h := (width b W).bitsPer (p:=p) (m:=m)
  have base := e.nat (matrixAt b W)
  have idx := (base.add (hi.mul (e.nat h.read))).add hj
  apply fetch e idx
  · intro y
    let x := π y
    have he := x.areas
    have cap : x.J.size = x.a * bitsPer p m x.a := x.size
    have hi' : (i y).val < x.a := (i y).isLt
    have hj' : (j y).val < bitsPer p m x.a := (j y).isLt
    have hw := Nat.mul_le_mul_right (bitsPer p m x.a) hi'
    rw [Nat.succ_mul] at hw
    unfold Job.static
    change _ ∨ _ ∨ _ ∨
      Rank.Deploy.header rankOrder ≤ x.J.M + (i y).val * bitsPer p m x.a + (j y).val ∧
      x.J.M + (i y).val * bitsPer p m x.a + (j y).val < x.J.tmp
    omega
  · exact fun _ _ h => h.2 _ _
  · exact (Bound.const E.n (Fintype.card (Orbit.Shifts.Shift (25*m)))).of_le fun _ => code_le _

end Task
end Word3.Probe.Link.Launch
