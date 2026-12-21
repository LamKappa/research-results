import Word3.LinkPageRows

/-! Indexed primary order and concrete field access for both current
and trial plans in the weighted kernel. -/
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

structure Side {r : ℕ} (S : (y : Page p m W U) → Task.Side b y.task r) : Prop where
  data : ∀ y u, Ready b y u →
    u r=(S y).start ∧ u (r+1)=(Collision.primaries (S y).val).length ∧
      Rank.Partition.data u (S y).start (Collision.unique (S y).val)
        (Rank.Deploy.moved (S y).offset (S y).val)

section
variable {r : ℕ} {S : (y : Page p m W U) → Task.Side b y.task r}
    (h : Side S)
include h

theorem Side.count : NatFast (ctx b W U) (fun x => (Grouped.keys (S x).val).card) := by
  apply fixed (ctx b W U).self (r+1)
  · intro x
    have := (S x).reg
    exact .inl (by omega)
  · intro x y u
    rw [unique_size,Collision.unique,List.length_map]
    exact (h.data _ _ u).2.1
  · intro x
    have := x.task.areas
    exact (S x).length.trans (by change x.task.J.n ≤ x.task.J.tmp;omega)

theorem Side.start : NatFast (ctx b W U) (fun y => (S y).start) :=
  fixed (ctx b W U).self r
    (fun x => .inl (by have := (S x).reg;omega))
    (fun _ _ u => (h.data _ _ u).1)
    (fun x => (Nat.le_add_right _ _).trans (S x).high)

theorem Side.pos (e : Embeds E (ctx b W U) π) (j : Y → ℕ) (hj : NatFast E j)
    (hi : ∀ y, j y < (Grouped.keys (S (π y)).val).card) :
    NatFast E (fun y => (S (π y)).position (j y)) := by
  apply fetch e ((e.nat h.start).add hj)
  · intro y
    have := (π y).task.areas
    have := (S (π y)).low
    have := (S (π y)).high
    have := (hi y).trans_le (S (π y)).length
    left
    unfold J Job.static;omega
  · intro y u hu
    have he := (hi y).trans_eq (unique_size _)
    have g := (h.data _ _ hu).2.2 ⟨_,he⟩
    rw [Task.Side.position,item_get _ _ he]
    exact g
  · refine ⟨W,fun y => ?_⟩
    have := (π y).task.areas
    have bound := ((S (π y)).position_ok (hi y)).1
    rw [e.n]
    exact le_trans (by omega : (S (π y)).position (j y) ≤ (π y).task.J.tmp) (π y).task.memory

theorem Side.read : Reads (ctx b W U) (p:=p) (k:=25*m)
    (a:=fun x => x.task.a) (d:=fun x => directRows p m x.task.a) (v:=fun x => x.v)
    (fun x => (Grouped.keys (S x).val).card)
    (fun x j => Task.fields b x.task x.trial ((S x).label (item (S x).val j))) := by
  refine ⟨h.count,?_⟩
  intro Y E π e j hj hm
  let i := fun y => (S (π y)).pos (hm y)
  have f := labels e (pos:=i) (h.pos e j hj hm)
  have g : (fun y => Task.fields b (π y).task (π y).trial ((π y).task.J.all (i y))) =
      (fun y => Task.fields b (π y).task (π y).trial ((S (π y)).label (item (S (π y)).val (j y)))) :=
    funext fun y => congrArg (Task.fields b (π y).task (π y).trial) ((S (π y)).value (hm y))
  rw [g] at f
  exact f

end

theorem leftSide (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    Side (fun y : Page p m W U => Task.A b y.task) :=
  ⟨fun _ _ h => ⟨h.fixed.directory.aPos,h.fixed.directory.aCount,h.offsets.left⟩⟩
theorem rightSide (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    Side (fun y : Page p m W U => Task.B b y.task) :=
  ⟨fun _ _ h => ⟨h.fixed.directory.bPos,h.fixed.directory.bCount,h.offsets.right⟩⟩
theorem targetSide (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    Side (fun y : Page p m W U => Task.C b y.task) :=
  ⟨fun _ _ h => ⟨h.fixed.directory.cPos,h.fixed.directory.cCount,h.offsets.target⟩⟩

theorem source (b : Orbit.Fixed p (25*m)) (W U : ℕ) :
    Source (ctx b W U) (panel b) :=
  ⟨(width b W U).directRows,width b W U,tail b W U,shifts b W U,
    (leftSide b W U).read,(rightSide b W U).read,(targetSide b W U).read⟩

end Page
end Word3.Probe.Link.Launch
