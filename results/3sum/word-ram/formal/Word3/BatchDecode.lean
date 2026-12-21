import Word3.BatchInterface

/-! Four coordinates of an actual batch ordinal. The quotient/remainder
code has nonzero divisors even if the set of target records is empty. -/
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
variable {Q : X → Task T w} {u : (x : X) → (Q x).Chunk}

theorem separate {a b : X → ℕ} {U V : X → Type} {x : (y : X) → U y × V y}
    {A : (y : X) → U y ≃ Fin (a y)} {B : (y : X) → V y ≃ Fin (b y)}
    (size : NatFast C b) (h : NatFast C fun y => (product (A y) (B y) (x y)).val) :
    NatFast C (fun y => (A y (x y).1).val) ∧
    NatFast C (fun y => (B y (x y).2).val) := by
  have ht (y) : 0 < b y := Nat.zero_lt_of_lt (B y (x y).2).isLt
  have he (y) : finProdFinEquiv.symm (product (A y) (B y) (x y)) =
      (A y (x y).1,B y (x y).2) :=
    finProdFinEquiv.symm_apply_apply _
  exact ⟨(h.div size).change (fun y => congrArg (fun t => t.1.val) (he y)),
    (h.mod size ht).change (fun y => congrArg (fun t => t.2.val) (he y))⟩

structure Group (C : Context X) (Q : X → Task T w) (u : (x : X) → (Q x).Chunk) : Prop where
  direct : Series C (N:=fun x => (Q x).d) (fun x => (u x).1.1)
  origin : Series C (N:=fun x => (Q x).d) (fun x => (u x).1.2.1)
  ids : Series C (N:=fun x => (Q x).l) (fun x => (u x).1.2.2)
  back : Series C (N:=fun x => (Q x).W-(Q x).j) (fun x => (u x).2)

theorem Group.pull (h : Group C Q u) (e : Embeds E C π) :
    Group E (Q ∘ π) (fun y => u (π y)) :=
  ⟨h.direct.pull e,h.origin.pull e,h.ids.pull e,h.back.pull e⟩

theorem Interface.decode (h : Interface C Q)
    (id : NatFast C (fun x => (Q x).gid (u x))) :
    Group C Q u := by
  let a := fun x => Numbering.labels p (Q x).d
  let b := fun x => Numbering.labels 2 (Q x).d
  let i := fun x => Numbering.vectors (Equiv.refl (Fin T.block.batches)) (Q x).l
  let s := fun x => Numbering.labels 2 ((Q x).W-(Q x).j)
  have h₁ := separate (x:=u) (A:=fun x => product (a x) (product (b x) (i x)))
    (B:=s) (h.suffix.capacity 2) id
  have w := h.src.a.capacity T.block.batches
  have t := (h.src.d.capacity 2).mul w
  have h₂ := separate (x:=fun x => (u x).1) (A:=a) (B:=fun x => product (b x) (i x)) t h₁.1
  have h₃ := separate (x:=fun x => (u x).1.2) (A:=b) (B:=i) w h₂.2
  exact ⟨Series.of_label h.src.d h₂.1,Series.of_label h.src.d h₃.1,
    Series.unpack (Link.positive_batches T.valid) (Equiv.refl _) h.src.a h₃.2,
    Series.of_label h.suffix h₁.2⟩

theorem Interface.request (h : Interface C Q)
    {r : (x : X) → (Q x).Request} (i : NatFast C (fun x => (Q x).rid (r x))) :
    NatFast C (fun x => (r x).1.val) ∧ Series C (N:=fun x => (Q x).l)
      (fun x => (r x).2) := by
  have a := separate (x:=r) (A:=fun x => Equiv.refl (Fin (Q x).data.target.card))
    (B:=fun x => Numbering.vectors (Fintype.equivFin (Dims.Full p (25*m))) (Q x).l)
    h.remaining i
  exact ⟨a.1,Series.unpack Fintype.card_pos (Fintype.equivFin _) h.src.a a.2⟩

end Word3.DenseJob
