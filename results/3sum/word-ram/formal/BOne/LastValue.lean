import BOne.LastMasked

/- Adapted from Word3/LastColumn.lean in W1 for the B1 integer design. -/

/-! Equivalence of a zero-masked full input and the physically
retained part of the signed terminal, for each monomial and carry. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace BOne.Last
open Word3
open Ram Grouped Rank Carry
variable {κ p m k d h l n w : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}

variable (T : BOne.Setup.Rig κ p m k) (x : Instance) (v b M : ℕ) (q : Pattern d)

abbrev plan (_T : BOne.Setup.Rig κ p m k) (x : Instance) (v b M : ℕ) (q : Pattern d) :=
  selectedPlan p x b M BOne.Size.order (BOne.Dims.highRows p m (k*v)) (BOne.Dims.lowRows p m (k*v))
    (BOne.Dims.colorRows p m (k*v)) (BOne.Size.empty p d) q

def fA (r : Columns.Job (d+1)) :=
  firstWeight x (signedData p x b M q) (plan T x v b M q) (Columns.left x b M r)

def fB (r : Columns.Job (d+1)) :=
  secondWeight x (signedData p x b M q) (plan T x v b M q) (Columns.right x b M r)

theorem value (r : Columns.Job (d+1)) (i : Fin x.c) (e : Dig p (BOne.Dims.highRows p m (k*v))) :
    (signedData p x b M q).weighted (plan T x v b M q) (x.C i) e
      (fA T x v b M q r) (fB T x v b M q r) =
    Bins.columnFor T x v b M q r (x.C i) e := by
  have eq := masked x (signedData p x b M q) (plan T x v b M q) rfl rfl (x.C i) e
    (Columns.left x b M r) (Columns.right x b M r)
  exact eq

theorem primary (i : Fin x.c) {rep : Fin x.c → Fin x.c} (hr : Columns.Reps x rep)
    (hi : rep i = i) : i ∈ Collision.primaries x.C :=
  by
    have h : rep i = BOne.Bins.primary x.C i :=
      Fin.ext (Nat.le_antisymm (hr.first _ _ (BOne.Bins.primary_spec x.C i).2)
        (BOne.Bins.primary_le _ _ _ (hr.same i)))
    have he := (BOne.Bins.primary_spec x.C i).1
    rw [←h,hi] at he
    simp [Collision.primaries,he]

theorem corrected {rep : Fin x.c → Fin x.c} (hr : Columns.Reps x rep)
    (r : Columns.Job (d+1)) (site : ℕ) (s : Store)
    (ready : ∀ i ∈ Collision.primaries x.C, ∀ e : Dig p (BOne.Dims.highRows p m (k*v)),
      s (site + i.val*p^BOne.Dims.highRows p m (k*v) + (Numbering.labels p _ e).val) =
       (signedData p x b M q).weighted (plan T x v b M q) (x.C i) e
         (fA T x v b M q r) (fB T x v b M q r)) :
    Columns.Corrected x rep (Bins.columnFor T x v b M q) r site s := by
  intro i hi e
  have h := ready i (primary x i hr hi) e
  rw [Nat.add_assoc] at h
  exact h.trans (value T x v b M q r i e)

end BOne.Last
