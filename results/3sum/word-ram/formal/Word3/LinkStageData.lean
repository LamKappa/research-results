import Word3.LinkPadded

/-! The high, middle and tail lengths are obtained from the three
active counters. The complete block count is read independently of
their current values. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000
namespace Word3.Probe.Link.Launch
open Orbit Finset Ram Axes Rank.Deploy
open scoped Classical

variable {p m W : ℕ} [Fact p.Prime] {b : Orbit.Fixed p (25*m)}

variable {U : ℕ}
variable {κ k : ℕ} {T : Routes.Kit κ p m k}

namespace Stage
variable {x : Stage T W U} {D : Device} {mem : Store} {Y : Type}
  {E : Context Y} {π : Y → Stage T W U} {a f : Y → ℕ}

theorem fetch (e : Embeds E (ctx T W U) π)
    (addr : NatFast E a) (slot : ∀ y, (π y).HeldSlot (a y))
    (read : ∀ y z, (π y).Ready z → z (a y)=(f y:ℤ))
    (bound : Bound E.n f) : NatFast E f := by
  apply NatFast.port (addr.sub (NatFast.const E 9)) _ bound
  intro y d m h
  have r : (π y).Input d := e.ready h
  obtain ⟨u,hu,he⟩ := r.read
  have := r.bound
  have := HeldSlot.bounds _ (slot y)
  exact ⟨by omega,(he _ (slot y)).trans (read _ _ hu)⟩

theorem fixed (e : Embeds E (ctx T W U) π) (i : ℕ)
    (static : ∀ y, (π y).J.static i)
    (read : ∀ y z, (π y).Ready z → z i=(f y:ℤ))
    (bound : ∀ y, f y ≤ (π y).J.tmp) : NatFast E f :=
  fetch e (NatFast.const E i) (fun y => .inl (static y)) read
    ⟨W,fun y => by rw [e.n];exact (bound y).trans (π y).task.memory⟩

theorem areas (x : Stage T W U) :
    60 ≤ Rank.Deploy.header rankOrder ∧ Rank.Deploy.header rankOrder+63 < reps rankOrder ∧
    reps rankOrder ≤ x.J.O ∧ x.J.O+4*x.J.total=x.J.M ∧
    x.J.M+x.J.size=x.J.B ∧ x.J.B ≤ x.J.rows ∧ x.J.rows+x.J.H*x.J.total ≤ x.J.ids ∧
    x.J.ids ≤ x.J.positions ∧ x.J.positions+3*x.J.n=x.J.tmp := x.task.areas

variable (T : Routes.Kit κ p m k) (W U : ℕ)

theorem read_n : NatFast (ctx T W U) (ctx T W U).n :=
  fixed (ctx T W U).self (Task.H+15)
    (fun x => by have := x.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.saved.n)
    (fun x => by have := x.areas;change x.J.n ≤ x.J.tmp;omega)

theorem depth_read : Width (ctx T W U) (fun x => x.v) := by
  have e := Width.outer T.cfg (read_n T W U)
  exact ⟨e.read.change fun x => x.depth.symm,e.short.of_le fun x => x.depth.le⟩

theorem width : Width (ctx T W U) (fun x => x.a) := (depth_read T W U).left k

theorem high_width : Width (ctx T W U) (fun x => highRows p m x.a) :=
  (width T W U).left (Scale.prefixRows p m)
theorem mid_width : Width (ctx T W U) (fun x => lowRows p m x.a) :=
  (width T W U).left (Scale.bandRows p m)

theorem shortH : Width (ctx T W U) (fun x => x.h) := by
  have hz : LogCount (ctx T W U).n (fun x => x.h) :=
    (high_width T W U).short.of_le fun x => x.high
  refine ⟨fetch (ctx T W U).self (NatFast.const _ (Task.H+8))
    ?_ (fun _ _ h => h.counts.high) hz.tiny.bound,hz⟩
  intro x
  have := x.areas
  left
  simp only [Job.static,Task.H,id_eq]
  omega

theorem shortD : Width (ctx T W U) (fun x => x.l) := by
  have hz : LogCount (ctx T W U).n (fun x => x.l) :=
    (mid_width T W U).short.of_le fun x => x.middle
  refine ⟨fetch (ctx T W U).self (NatFast.const _ (Task.H+9))
    ?_ (fun _ _ h => h.counts.middle) hz.tiny.bound,hz⟩
  intro x
  have := x.areas
  left
  simp only [Job.static,Task.H,id_eq]
  omega

theorem tail_read : Width (ctx T W U) (fun x => x.t) := by
  have hz : LogCount (ctx T W U).n (fun x => x.t) :=
    ((width T W U).left (Scale.tailRows p m)).short.of_le fun x => x.tail
  refine ⟨fetch (ctx T W U).self (NatFast.const _ (Task.H+10))
    ?_ (fun _ _ h => h.counts.tail) hz.tiny.bound,hz⟩
  intro x
  have := x.areas
  left
  simp only [Job.static,Task.H,id_eq]
  omega

theorem prefixAt :
    NatFast (ctx T W U) (fun x => x.J.O) :=
  fixed (ctx T W U).self (Task.H+28)
    (fun x => by have := x.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.saved.high)
    (fun x => by have := x.areas;exact (by change x.J.O ≤ x.J.tmp;omega))

theorem bandAt :
    NatFast (ctx T W U) (fun x => x.J.O+x.J.total) :=
  fixed (ctx T W U).self (Task.H+29)
    (fun x => by have := x.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.saved.middle)
    (fun x => by have := x.areas;exact (by change x.J.O+x.J.total ≤ x.J.tmp;omega))

theorem tailAt :
    NatFast (ctx T W U) (fun x => x.J.O+2*x.J.total) :=
  fixed (ctx T W U).self (Task.H+30)
    (fun x => by have := x.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.saved.tail)
    (fun x => by have := x.areas;exact (by change x.J.O+2*x.J.total ≤ x.J.tmp;omega))

theorem matrixAt :
    NatFast (ctx T W U) (fun x => x.J.M) :=
  fixed (ctx T W U).self (Task.H+13)
    (fun x => by have := x.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.inputs.1.matrixBase)
    (fun x => by have := x.areas;exact (by change x.J.M ≤ x.J.tmp;omega))

theorem lengthA :
    NatFast (ctx T W U) (fun x => x.J.x.a) :=
  fixed (ctx T W U).self (Task.H+16)
    (fun x => by have := x.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.saved.a)
    (fun x => by have := x.areas;exact x.sh.task.valid.admissible.lengthA.trans (by change x.J.n ≤ x.J.tmp;omega))

theorem lengthB :
    NatFast (ctx T W U) (fun x => x.J.x.b) :=
  fixed (ctx T W U).self (Task.H+17)
    (fun x => by have := x.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.saved.b)
    (fun x => by have := x.areas;exact x.sh.task.valid.admissible.lengthB.trans (by change x.J.n ≤ x.J.tmp;omega))

theorem lengthC :
    NatFast (ctx T W U) (fun x => x.J.x.c) :=
  fixed (ctx T W U).self (Task.H+18)
    (fun x => by have := x.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.saved.c)
    (fun x => by have := x.areas;exact x.sh.task.valid.admissible.lengthC.trans (by change x.J.n ≤ x.J.tmp;omega))

theorem shifts :
    Schedule.Access (ctx T W U) (M:=fun x => x.a) (N:=fun x => bitsPer p m x.a)
      (fun x => candidate T.block x.a) := by
  constructor
  intro Y E π e i hi j hj
  apply Ram.Static.decode _ (Ram.code_inj _)
  have h := (width T W U).bitsPer (p:=p) (m:=m)
  have idx := ((e.nat (matrixAt T W U)).add (hi.mul (e.nat h.read))).add hj
  apply fetch e idx
  · intro y
    let x := π y
    have := x.areas
    have cap : x.J.size = x.a * bitsPer p m x.a := x.matrix_shape
    have hi' : (i y).val < x.a := (i y).isLt
    have hj' : (j y).val < bitsPer p m x.a := (j y).isLt
    have hu := Nat.mul_le_mul_right (bitsPer p m x.a) hi'
    rw [Nat.succ_mul] at hu
    left
    change x.J.static (x.J.M + (i y).val * bitsPer p m x.a + (j y).val)
    unfold Job.static;omega
  · exact fun _ _ h => h.shift _ _
  · exact (Bound.const E.n (Fintype.card (Orbit.Shifts.Shift (25*m)))).of_le fun _ => code_le _

end Stage
end Word3.Probe.Link.Launch
