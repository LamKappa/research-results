import Word3.MainScreen
import Word3.PlainBridge

/-! Recover the deletion bit at each original position in the same store
used by the column filler. The read, subtraction and signed multiplication
are part of the generated code. The schedule bounds cover every integer
key, including absent keys and zero-weight groups. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3050
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
    {X : Type} {C : Context X} {u : X → Prepare.Data T w}

private theorem suppress {f : X → ℤ} {addr : X → ℕ} (deleted : X → Bool)
    (val : Fast C f) (read : NatFast C addr)
    (atBit : ∀ {i D s}, C.ready i D s →
      addr i < D.words ∧ s (addr i) = ↑(deleted i).toNat) :
    Fast C (fun i => if deleted i then 0 else f i) := by
  have bit : NatFast C (fun i => (deleted i).toNat) :=
    NatFast.load read atBit ((Bound.const C.n 1).of_le fun i => Bool.toNat_le _)
  apply (((Fast.const C 1).sub bit).mul val).change
  intro i
  cases he : deleted i <;> simp [he]

private theorem flag_read (q : (i : X) → Mask (u i))
    (e : Embeds C (Setup.live T w) u) {a : X → ℕ} (ha : NatFast C a) :
    NatFast C (fun i => Setup.ranks (u i) +
      ((J (u i) (q i)).O + 3*(J (u i) (q i)).total + a i)) := by
  have back := (Setup.back T w).chain e
  have origin := back.nat (Setup.ranks_read T w)
  have n := back.nat (Setup.raw T w).size
  have count := back.nat (Setup.raw T w).all
  have lab := (NatFast.const C (reps rankOrder)).add ((NatFast.const C 3).mul n)
  exact origin.add ((lab.add ((NatFast.const C 3).mul count)).add ha)

private theorem flag_inside {b d N W i : ℕ} {R : Job p rankOrder}
    (reg : R.Regions d W) (area : b+d ≤ N) (hi : i < R.total) :
    b + (R.O + 3*R.total + i) < N := by
  have ord := reg.order
  have stop := reg.full
  omega

private def eraseA (x : Prepare.Data T w) (q : Mask x) (j : Fin x.inst.a) :=
  Labels.collides (Grouped.keys x.inst.A) ((selected x q).full ∘ (J x q).D.x) (x.inst.A j)

private def eraseB (x : Prepare.Data T w) (q : Mask x) (j : Fin x.inst.b) :=
  Labels.collides (Grouped.keys x.inst.B) ((selected x q).full ∘ (J x q).D.y) (x.inst.B j)

private theorem erase_spec (T : Routes.Kit κ p m k) (x : Instance)
    (v n b a w ell size : ℕ) {d : ℕ} (q : Pattern d) (t : Columns.Job (d+1)) (z : ℤ) :
    let R := plain p m k x v n b a w ell size q
    let P := choice T x v n b a w ell size q
    ((if Labels.collides (Grouped.keys x.A) (P.full ∘ R.D.x) z then 0
        else Columns.left x b (n^a) t z) = Last.fA T x v b (n^a) q t z) ∧
    ((if Labels.collides (Grouped.keys x.B) (P.full ∘ R.D.y) z then 0
        else Columns.right x b (n^a) t z) = Last.fB T x v b (n^a) q t z) := by
  simp only [choice,Job.D,plain,id,Last.fA,Last.fB,Last.firstWeight,Last.secondWeight,Last.mask]
  exact ⟨rfl,rfl⟩

private theorem applyA (x : Prepare.Data T w) (q : Mask x) (t : terms x) (j : Fin x.inst.a) :
    (if eraseA x q j then 0 else Columns.left x.inst (Scale.base κ) (x.n^κ) t (x.inst.A j)) =
      left x q t (x.inst.A j) :=
  (erase_spec T x.inst (Scale.outer m k x.n) x.n (Scale.base κ) κ w x.bits x.cells q t
    (x.inst.A j)).1

private theorem applyB (x : Prepare.Data T w) (q : Mask x) (t : terms x) (j : Fin x.inst.b) :
    (if eraseB x q j then 0 else Columns.right x.inst (Scale.base κ) (x.n^κ) t (x.inst.B j)) =
      right x q t (x.inst.B j) :=
  (erase_spec T x.inst (Scale.outer m k x.n) x.n (Scale.base κ) κ w x.bits x.cells q t
    (x.inst.B j)).2

theorem maskA (q : (i : X) → Mask (u i)) (t : (i : X) → terms (u i))
    (e : Embeds C (Setup.live T w) u)
    (h : ∀ {i D s}, C.ready i D s →
      Fixed (u i) (q i) (Relocate.view (Setup.ranks (u i)) s) ∧
      ∃ W, (J (u i) (q i)).Regions (unit (u i)) W ∧
        Setup.ranks (u i)+unit (u i) ≤ D.words)
    (vals : Fill.Local C (fun i => (u i).inst.a) (fun i j =>
      Columns.left (u i).inst (Scale.base κ) ((u i).n^κ) (t i) ((u i).inst.A j))) :
    Fill.Local C (fun i => (u i).inst.a) (fun i j =>
      left (u i) (q i) (t i) ((u i).inst.A j)) := by
  intro Y E π emb j hj
  have addr := flag_read (fun y => q (π y)) (e.chain emb) hj
  refine (suppress (fun y => eraseA (u (π y)) (q (π y)) (j y)) (vals emb j hj) addr ?_).change
    (fun y => applyA (u (π y)) (q (π y)) (t (π y)) (j y))
  intro y D s ready
  obtain ⟨live,W,reg,area⟩ := h (emb.ready ready)
  refine ⟨flag_inside reg area ?_,live.marked.left (j y)⟩
  have low : (j y).val < (u (π y)).inst.a := (j y).isLt
  change (j y).val < Rank.Raw.total (u (π y)).inst
  unfold Rank.Raw.total
  omega

theorem maskB (q : (i : X) → Mask (u i)) (t : (i : X) → terms (u i))
    (e : Embeds C (Setup.live T w) u)
    (h : ∀ {i D s}, C.ready i D s →
      Fixed (u i) (q i) (Relocate.view (Setup.ranks (u i)) s) ∧
      ∃ W, (J (u i) (q i)).Regions (unit (u i)) W ∧
        Setup.ranks (u i)+unit (u i) ≤ D.words)
    (vals : Fill.Local C (fun i => (u i).inst.b) (fun i j =>
      Columns.right (u i).inst (Scale.base κ) ((u i).n^κ) (t i) ((u i).inst.B j))) :
    Fill.Local C (fun i => (u i).inst.b) (fun i j =>
      right (u i) (q i) (t i) ((u i).inst.B j)) := by
  intro Y E π emb j hj
  have shift := ((Setup.back T w).chain (e.chain emb)).nat (Setup.raw T w).left
  have addr := flag_read (fun y => q (π y)) (e.chain emb) (shift.add hj)
  refine (suppress (fun y => eraseB (u (π y)) (q (π y)) (j y)) (vals emb j hj) addr ?_).change
    (fun y => applyB (u (π y)) (q (π y)) (t (π y)) (j y))
  intro y D s ready
  obtain ⟨live,W,reg,area⟩ := h (emb.ready ready)
  refine ⟨flag_inside reg area ?_,live.marked.right (j y)⟩
  have low : (j y).val < (u (π y)).inst.b := (j y).isLt
  change (u (π y)).inst.a+(j y).val < Rank.Raw.total (u (π y)).inst
  unfold Rank.Raw.total
  omega

private theorem masked_bound {H : Type} [DecidableEq H] {r bound : ℕ}
    (v : Fin r → ℤ) (tag : ℤ → H) {f : ℤ → ℤ} {z : ℤ}
    (h : (f z).natAbs ≤ bound) : (Last.mask v tag f z).natAbs ≤ bound := by
  unfold Last.mask
  split
  · exact Nat.zero_le _
  · exact h

theorem left_bound (x : Prepare.Data T w) (q : Mask x) {t : terms x}
    (ht : t ∈ Columns.schedule (Scale.internal κ x.n+1) (Columns.capacity p)) (z : ℤ) :
    (left x q t z).natAbs ≤ (x.n+2)^U κ p w :=
  masked_bound _ _ (Columns.left_bound x.ok (Nat.zero_lt_of_lt (Scale.base_ge κ)) (x.n^κ) ht z)

theorem right_bound (x : Prepare.Data T w) (q : Mask x) {t : terms x}
    (ht : t ∈ Columns.schedule (Scale.internal κ x.n+1) (Columns.capacity p)) (z : ℤ) :
    (right x q t z).natAbs ≤ (x.n+2)^U κ p w :=
  masked_bound _ _ (Columns.right_bound x.ok (Nat.zero_lt_of_lt (Scale.base_ge κ)) (x.n^κ) ht z)

end Word3.Main
