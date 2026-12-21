import Word3.LastMask

/-! Equivalence of a zero-masked full input and the physically
retained part of the signed terminal, for each monomial and carry. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
namespace Word3.Last
open Ram Grouped Rank Carry Probe.Axes
variable {κ p m k d h l n w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

variable (T : Routes.Kit κ p m k) (x : Instance) (v b M : ℕ) (q : Pattern d)

abbrev plan :=
  selectedPlan p x b M rankOrder (highRows p m (k*v)) (lowRows p m (k*v))
    (tailRows p m (k*v)) (reports T.block (k*v) x b M) q

def fA (r : Columns.Job (d+1)) :=
  firstWeight x (signedData p x b M q) (plan T x v b M q) (Columns.left x b M r)

def fB (r : Columns.Job (d+1)) :=
  secondWeight x (signedData p x b M q) (plan T x v b M q) (Columns.right x b M r)

theorem value (r : Columns.Job (d+1)) (i : Fin x.c) (e : Dig p (highRows p m (k*v))) :
    (signedData p x b M q).weighted (plan T x v b M q) (x.C i) e
      (fA T x v b M q r) (fB T x v b M q r) =
    Columns.columnFor T x v b M q r (x.C i) e := by
  have eq := masked x (signedData p x b M q) (plan T x v b M q) rfl rfl (x.C i) e
    (Columns.left x b M r) (Columns.right x b M r)
  let L := retained T.block (k*v) x b M q
  let y := highMap p m (k*v) e
  have z := retained_read T.block (k*v) x b M q i e (Columns.left x b M r) (Columns.right x b M r)
  have u := Seed.correct T L (Columns.left x b M r) (Columns.right x b M r)
    (Nat.le_of_lt_succ (selected p m (k*v) (tailRows p m (k*v))).isLt)
    (x.C i) (key_mem x.C i) y.1 y.2
  exact eq.trans (z.symm.trans u.symm)

theorem primary (i : Fin x.c) {rep : Fin x.c → Fin x.c} (hr : Columns.Reps x rep)
    (hi : rep i = i) : i ∈ Collision.primaries x.C :=
  (Columns.primary_fixes i).mp ((Columns.rep_primary hr i).symm.trans hi)

theorem corrected {rep : Fin x.c → Fin x.c} (hr : Columns.Reps x rep)
    (r : Columns.Job (d+1)) (site : ℕ) (s : Store)
    (ready : ∀ i ∈ Collision.primaries x.C, ∀ e : Dig p (highRows p m (k*v)),
      s (site + i.val*p^highRows p m (k*v) + (Numbering.labels p _ e).val) =
       (signedData p x b M q).weighted (plan T x v b M q) (x.C i) e
         (fA T x v b M q r) (fB T x v b M q r)) :
    Columns.Corrected x rep (Columns.columnFor T x v b M q) r site s := by
  intro i hi e
  have h := ready i (primary x i hr hi) e
  rw [Nat.add_assoc] at h
  exact h.trans (value T x v b M q r i e)

end Word3.Last
