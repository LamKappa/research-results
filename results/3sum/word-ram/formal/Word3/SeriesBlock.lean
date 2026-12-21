import Word3.Series
import Word3.ReadTable

/-! Exchanging the two indices in a packed label and computing one
fixed inner block. Both index arithmetic and table access are paid. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Ram
open ReadTable Blocks
variable {X Y A B U : Type} {C : Context X} {D : Context Y} {π : Y → X}
    {N : X → ℕ} {k p : ℕ} {V : (x : X) → flat k (N x) → A}
    {G : (x : X) → flat k (N x) → B} {J : (x : X) → flat k (N x) → U}

theorem Series.block [Fintype A] (n : NatFast C N) (h : Series C V) :
    Series C (N:=N) (fun x t i => V x (permute (N x) k (t,i))) := by
  constructor
  intro Y E π f j hj
  apply Static.pi
  intro i
  apply h.get f (fun y => permute (N (π y)) k (j y,i))
  exact hj.add ((f.nat n).mul (NatFast.const E i.val))

theorem Series.axis [Fintype A] [Fintype B] [Fintype U] (n : NatFast C N)
    (h : Series C V) (g : Series C G) (r : Series C J) :
    Series C (N:=N) (fun x =>
      Blocks.perm.symm (Reorder.change (permute (N x) k) (V x),
        Reorder.change (permute (N x) k) (G x),Reorder.change (permute (N x) k) (J x))) :=
  (h.pair (g.pair r)).block n

theorem Series.pack_auto [Nonempty A] {b : ℕ} {V : (x : X) → Fin (N x) → A}
    (h : Series C V) (w : Width C N) (e : A ≃ Fin b) :
    NatFast C (fun x => (Numbering.vectors e (N x) (V x)).val) := by
  have hb : 0 < b := by
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact Nat.zero_lt_of_lt (e a).isLt
  exact h.pack w hb e

theorem Series.label [NeZero p] {v : (x : X) → Rank.Dig p (N x)}
    (h : Series C v) (w : Width C N) :
    NatFast C (fun x => (Numbering.labels p (N x) (v x)).val) :=
  h.pack w (NeZero.pos _) (ZMod.finEquiv p).toEquiv.symm

theorem Series.of_label [NeZero p] {v : (x : X) → Rank.Dig p (N x)}
    (w : Width C N) (h : NatFast C (fun x => (Numbering.labels p (N x) (v x)).val)) :
    Series C v :=
  Series.unpack (NeZero.pos _) (ZMod.finEquiv p).toEquiv.symm w h

theorem Series.equal [Fintype A] [DecidableEq A] {u v : (x : X) → Fin (N x) → A}
    (w : Width C N) (h : Series C u) (g : Series C v) :
    Tests C (fun x => u x = v x) := by
  let h0 : ReadEach C N (fun x i => boolNat (u x i ≠ v x i)) :=
    fun f j hj => (h.get f j hj).pair (g.get f j hj) (fun t => boolNat (t.1 ≠ t.2))
  have tot := NatFast.sum (f:=fun x i => boolNat (u x i ≠ v x i)) w.read w.short.tiny h0
  apply Tests.change (P:=fun x => (∑ i, boolNat (u x i ≠ v x i)) = 0)
    (tot.eq (NatFast.const C 0))
  intro x
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _),funext_iff]
  simp [boolNat]

end Word3.Ram
