import Word3.LinkPage

/-! Descriptor reads at the actual installed lengths. The full high
stride, each projection address and the ordered shift alphabet are
visible on both the current-plan and the extended-plan paths. -/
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
namespace Page
variable {x : Page p m W U} {D : Device} {mem : Store}
  {Y : Type} {E : Context Y} {π : Y → Page p m W U} {a f : Y → ℕ}

theorem fixed (e : Embeds E (ctx b W U) π) (i : ℕ)
    (static : ∀ y, (π y).task.J.static i)
    (read : ∀ y z, Ready b (π y) z → z i=(f y:ℤ))
    (bound : ∀ y, f y ≤ (π y).task.J.tmp) : NatFast E f :=
  fetch e (NatFast.const E i) (fun _ => .inl (static _)) read
    ⟨W,fun y => by rw [e.n];exact (bound y).trans (π y).task.memory⟩

theorem width (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    Width (ctx b W U) (fun x => x.task.a) := by
  have hz : LogCount (ctx b W U).n (fun x => x.task.a) := ⟨W,fun x => x.task.blocks⟩
  refine ⟨fetch (ctx b W U).self (NatFast.const _ (Task.H+19))
    ?_ (fun _ _ h => h.fixed.blocks) hz.tiny.bound,hz⟩
  intro x
  have := x.task.areas
  left
  simp only [Job.static,Task.H,id_eq,J]
  omega

theorem tail (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    Width (ctx b W U) (fun x => x.v) := by
  have hw := (width b W U).left (Scale.tailRows p m) |>.add (Width.const _ 1)
  have bound (x : Page p m W U) : x.v ≤ Scale.tailRows p m*x.task.a+1 := by
    have h : x.task.v ≤ Scale.tailRows p m*x.task.a := x.task.tail
    unfold v Task.length
    split <;> omega
  refine ⟨fetch (ctx b W U).self (NatFast.const _ (Task.H+10)) ?_
    (fun _ _ h => h.counts.tail) (hw.read.word.of_le bound),hw.short.of_le bound⟩
  intro x
  have := x.task.areas
  left
  simp only [Job.static,Task.H,id_eq,J]
  omega

theorem high_width (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    Width (ctx b W U) (fun x => x.task.h) := (width b W U).left (Scale.prefixRows p m)
theorem mid_width (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    Width (ctx b W U) (fun x => x.task.l) := (width b W U).left (Scale.bandRows p m)

theorem prefixAt (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    NatFast (ctx b W U) (fun x => x.task.J.O) :=
  fixed (ctx b W U).self (Task.H+28)
    (fun x => by have := x.task.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.saved.high)
    (fun x => by have := x.task.areas;exact (by change x.task.J.O ≤ x.task.J.tmp;omega))

theorem bandAt (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    NatFast (ctx b W U) (fun x => x.task.J.O+x.task.J.total) :=
  fixed (ctx b W U).self (Task.H+29)
    (fun x => by have := x.task.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.saved.middle)
    (fun x => by have := x.task.areas;exact (by change x.task.J.O+x.task.J.total ≤ x.task.J.tmp;omega))

theorem tailAt (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    NatFast (ctx b W U) (fun x => x.task.J.O+2*x.task.J.total) :=
  fixed (ctx b W U).self (Task.H+30)
    (fun x => by have := x.task.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.saved.tail)
    (fun x => by have := x.task.areas;exact (by change x.task.J.O+2*x.task.J.total ≤ x.task.J.tmp;omega))

theorem matrixAt (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    NatFast (ctx b W U) (fun x => x.task.J.M) :=
  fixed (ctx b W U).self (Task.H+13)
    (fun x => by have := x.task.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.inputs.1.matrixBase)
    (fun x => by have := x.task.areas;exact (by change x.task.J.M ≤ x.task.J.tmp;omega))

theorem lengthA (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    NatFast (ctx b W U) (fun x => x.task.J.x.a) :=
  fixed (ctx b W U).self (Task.H+16)
    (fun x => by have := x.task.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.saved.a)
    (fun x => by have := x.task.areas;exact x.task.valid.admissible.lengthA.trans (by change x.task.J.n ≤ x.task.J.tmp;omega))

theorem lengthB (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    NatFast (ctx b W U) (fun x => x.task.J.x.b) :=
  fixed (ctx b W U).self (Task.H+17)
    (fun x => by have := x.task.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.saved.b)
    (fun x => by have := x.task.areas;exact x.task.valid.admissible.lengthB.trans (by change x.task.J.n ≤ x.task.J.tmp;omega))

theorem lengthC (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    NatFast (ctx b W U) (fun x => x.task.J.x.c) :=
  fixed (ctx b W U).self (Task.H+18)
    (fun x => by have := x.task.areas;simp only [Job.static,Task.H,id_eq];omega)
    (fun _ _ h => h.fixed.saved.c)
    (fun x => by have := x.task.areas;exact x.task.valid.admissible.lengthC.trans (by change x.task.J.n ≤ x.task.J.tmp;omega))

theorem shifts (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    Schedule.Access (ctx b W U) (M:=fun x => x.task.a) (N:=fun x => bitsPer p m x.task.a)
      (fun x => candidate b x.task.a) := by
  constructor
  intro Y E π e i hi j hj
  apply Ram.Static.decode _ (Ram.code_inj _)
  have h := (width b W U).bitsPer (p:=p) (m:=m)
  have idx := ((e.nat (matrixAt b W U)).add (hi.mul (e.nat h.read))).add hj
  apply fetch e idx
  · intro y
    let x := (π y).task
    have := x.areas
    have cap : x.J.size = x.a * bitsPer p m x.a := x.size
    have hi' : (i y).val < x.a := (i y).isLt
    have hj' : (j y).val < bitsPer p m x.a := (j y).isLt
    have hu := Nat.mul_le_mul_right (bitsPer p m x.a) hi'
    rw [Nat.succ_mul] at hu
    left
    change x.J.static (x.J.M + (i y).val * bitsPer p m x.a + (j y).val)
    unfold Job.static;omega
  · exact fun _ _ h => h.shift _ _
  · exact (Bound.const E.n (Fintype.card (Orbit.Shifts.Shift (25*m)))).of_le fun _ => code_le _

end Page
end Word3.Probe.Link.Launch
