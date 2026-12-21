import Word3.BatchInput
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
namespace Task
variable (x : Task T w)
variable (U : Panel.Engine T) (u : x.Chunk)

theorem key_at (i : Fin (x.data.left.card+x.data.right.card)) :
    x.keys U u i.val = recordAddr U.alpha (x.column u) ((x.records u).rows i) := by
  unfold keys Panel.Engine.addresses
  rw [dite_eq_left i.isLt]

theorem left_item (i : Fin x.data.left.card) :
    x.keys U u i.val = leftSlot U.alpha ((x.records u).left i) ∧
      (x.records u).weight i.val = (x.records u).f i := by
  have q := x.key_at U u (Fin.castAdd _ i)
  rw [Panel.Dual.left_row] at q
  exact ⟨q,(x.records u).first i⟩

theorem right_item (i : Fin x.data.right.card) :
    let r := (x.records u).right i
    x.keys U u (x.data.left.card+i.val) =
      rightAddr U.alpha r.1 r.2.2.1 (x.column u r.2.1) r.2.2.2 ∧
    (x.records u).weight (x.data.left.card+i.val) = (x.records u).g i := by
  have q := x.key_at U u (Fin.natAdd _ i)
  rw [Panel.Dual.right_row] at q
  exact ⟨q,(x.records u).second i⟩

end Task

variable {Q : X → Task T w} {u : (x : X) → (Q x).Chunk}
variable (h : Interface C Q) (g : Group C Q u) (U : Panel.Engine T)
include h g

theorem local_items :
    Ram.Pairs.Local C (fun x => (Q x).count) (fun x => (Q x).keys U (u x))
      (fun x => ((Q x).records (u x)).weight) := by
  intro Y E π em j hj hv
  let n := fun y => (Q (π y)).data.left.card
  have size : NatFast E n := em.nat h.src.left.count
  let P : Y → Prop := fun y => j y < n y
  have tst : Tests E P := hj.lt size
  have left := E.enter P
  have right := E.enter (fun y => ¬P y)
  let il : (y : {y // P y}) → Fin (Q (π y.val)).data.left.card :=
    fun y => ⟨j y.val,y.2⟩
  let ir : (y : {y // ¬P y}) → Fin (Q (π y.val)).data.right.card :=
    fun y => ⟨j y.val-n y.val,by
      have h₁ : j y.val < n y.val + (Q (π y.val)).data.right.card := hv y.val
      have h₂ : ¬j y.val < n y.val := y.2
      unfold n at *;omega⟩
  have a := left_fast (h.pull (em.chain left)) (g.pull (em.chain left)) U
    (i:=il) (left.nat hj)
  have b := right_fast (h.pull (em.chain right)) (g.pull (em.chain right)) U
    (i:=ir) (right.nat (hj.sub size))
  have eq (y : {y // ¬P y}) : (Q (π y.val)).data.left.card+(ir y).val = j y.val :=
    Nat.add_sub_of_le (Nat.le_of_not_gt y.property)
  constructor
  · apply NatFast.cases tst
    · exact a.1.change (fun y => ((Q _).left_item U (u _) (il y)).1.symm)
    · apply b.1.change
      intro y
      exact ((Q _).right_item U (u _) (ir y)).1.symm.trans
        (congrArg ((Q _).keys U (u _)) (eq y))
  · apply Fast.cases tst
    · exact a.2.change (fun y => ((Q _).left_item U (u _) (il y)).2.symm)
    · apply b.2.change
      intro y
      exact ((Q _).right_item U (u _) (ir y)).2.symm.trans
        (congrArg ((Q _).records (u _)).weight (eq y))

end Word3.DenseJob
