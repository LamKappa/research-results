import Word3.ColumnRows

/-! Start a local tape at the fixed offset expected by the physical cell
    decoder. The two cells between this tape and the target digit array
    are reserved by that decoder. -/

namespace Word3.Columns
open Word3.Ram Word3.Kron Word3.Zero Word3.Zero.Low

variable {I m n : Store} {s w r D K count col out i p H b carry off N : ℕ}

theorem has_view {xs : List ℤ} (h : Packet.Has m (base+p) xs) :
    Packet.Has (Relocate.view base m) p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hh,ht⟩ := h
    exact ⟨hh,ih (by rwa [← Nat.add_assoc])⟩

theorem gathered (hd : 0 < D) (hroom : Room s w D K count col out) (hi : i < count)
    (hm : Params D b H count col out carry off N m) (h0 : m 21 = (i : ℤ)) (hfit : Fits w m)
    {U : Cell.Tables} (hshape : Shape D K U)
    (hx : Stripe m col count i (entriesOf U)) :
    ∃ n, Run I r s w (gather K) m n (gatherTime D K) ∧
      (Relocate.view base n) 0 = (D : ℤ) ∧
      (Relocate.view base n) 1 = (Emit.source 0 D K : ℤ) ∧
      Packet.Has (Relocate.view base n) (Emit.start 0 K) (Emit.tape (rows U)) ∧
      n 23 = (targetAt D K : ℤ) ∧ Guard base (targetAt D K) m n := by
  have hs := hroom.low_s
  have hw := hroom.short
  have hlo := hroom.src
  have hsl := hroom.fits
  obtain ⟨ha,ht,hend⟩ := base_lt D K
  have he := target_position D K
  obtain ⟨hal,hlen,hsize⟩ := hshape
  let x := Ram.set m 22 (col : ℤ)
  let y := Ram.set x 23 (startAt K : ℤ)
  have hcol : col ≤ s := (Nat.le_add_right _ _).trans hroom.input
  have r₁ : Run I r s w (.atom (.copy 22 12)) m x 16 :=
    run_copy (by omega) (by omega) hm.source (by rw [Int.natAbs_natCast]; omega)
  have r₂ : Run I r s w (.atom (.const 23 (startAt K : ℤ))) x y 16 :=
    run_nat (by omega) (by omega)
  have hline : Run I r s w (line [.copy 22 12,.const 23 (startAt K : ℤ)]) m y 35 :=
    .seq r₁ (.seq r₂ .skip)
  have hf : Guard base base m y := by
    intro j hj
    unfold stable base at hj
    exact (set_ne _ _ (by omega : j ≠ 23)).trans (set_ne _ _ (by omega : j ≠ 22))
  have hy : RowRegs D count i col (startAt K) y :=
    ⟨(hf.stable (.inl (by decide))).trans hm.cells,(hf.stable (.inl (by decide))).trans hm.one,
      (hf.stable (.inl (by decide))).trans hm.atoms,(hf.stable (.inl (by decide))).trans h0,
      (set_ne _ _ (by decide : 22 ≠ 23)).trans (set_same _ _ _),set_same _ _ _,
      (hf.stable (.inr (.inl rfl))).trans hm.zero⟩
  have hstripe := hx.move (n := y) (fun j _ => hf.high (by omega) (by omega))
  have hbound : col+(rows U).flatten.length*count ≤ s := by
    change col+(entriesOf U).length*count ≤ s
    rw [hsize]
    exact hroom.input
  obtain ⟨z,r₃,hregs,hdata,hg⟩ := group_run (I := I) (r := r)
    hd hal (by omega) (by omega) hbound hw hi hy (hline.safe hfit) hstripe
  have hlow : ∀ j, stable j → z j = m j :=
    fun j hj => (hg.stable hj).trans (hf.stable hj)
  let z₁ := Ram.set z 23 (targetAt D K : ℤ)
  let z₂ := Ram.set z₁ 64 (D : ℤ)
  let z₃ := Ram.set z₂ 65 (Emit.source 0 D K : ℤ)
  have htgt : targetAt D K ≤ w := by omega
  have r₄ : Run I r s w (.atom (.bin 23 .add 23 18)) z z₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, hregs.output, hlow _ (.inl (by decide)), hm.two, hlen, he]; omega)
      (by rwa [Int.natAbs_natCast])
  have r₅ : Run I r s w (.atom (.copy 64 16)) z₁ z₂ 16 :=
    run_copy (by omega) (by omega)
      ((set_ne _ _ (by decide : 16 ≠ 23)).trans ((hlow _ (.inl (by decide))).trans hm.dim))
      (by rw [Int.natAbs_natCast]; omega)
  have hbase : z₂ 0 = (base : ℤ) := (set_ne _ _ (by decide : 0 ≠ 64)).trans
      ((set_ne _ _ (by decide : 0 ≠ 23)).trans ((hlow _ (.inl (by decide))).trans hm.origin))
  have hsub : z₂ 23 = (targetAt D K : ℤ) :=
    (set_ne _ _ (by decide : 23 ≠ 64)).trans (set_same _ _ _)
  have r₆ : Run I r s w (.atom (.bin 65 .sub 23 0)) z₂ z₃ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hsub,hbase,targetAt,Int.natCast_add]; omega)
      (by rw [Int.natAbs_natCast]; unfold targetAt at htgt; omega)
  have rfinal : Run I r s w
      (line [.bin 23 .add 23 18,.copy 64 16,.bin 65 .sub 23 0]) z z₃ 52 :=
    .seq r₄ (.seq r₅ (.seq r₆ .skip))
  have hrun := Run.seq hline (Run.seq r₃ rfinal)
  have last (j : ℕ) (hj : stable j ∨ base+2 ≤ j) : z₃ j = z j := by
    unfold stable base at hj
    exact (set_ne _ _ (by omega : j ≠ 65)).trans
      ((set_ne _ _ (by omega : j ≠ 64)).trans (set_ne _ _ (by omega : j ≠ 23)))
  rw [show gatherTime D K = 35+(groupTime D (Emit.degrees K)+52+1)+1 by unfold gatherTime; omega]
  refine ⟨z₃,hrun,(set_ne _ _ (by decide : 64 ≠ 65)).trans (set_same _ _ _),
    set_same _ _ _,has_view ?_, (set_ne _ _ (by decide : 23 ≠ 65)).trans hsub,?_⟩
  · exact hdata.move (fun j hj => last _ (.inr (ha.trans hj)))
  · intro j hj
    rcases hj with hj | ⟨h₁,h₂⟩
    · exact (last _ (.inl hj)).trans (hlow j hj)
    · exact (last _ (.inr (by omega))).trans ((hg.high h₁ (by omega)).trans (hf.high h₁ h₁))

end Word3.Columns
