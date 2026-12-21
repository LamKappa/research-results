import Word3.StreamTransfer

/-! Every rank word is cleared on every use. No initial-zero assumption is
    needed, even after an unrelated frequency occupied the same buffer. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l a R d src dst p q k len N : ℕ} {e : Fin a ↪ Fin R}

theorem wipe_loop (hs : Buffer s q N) (hsw : s ≤ w)
    (hslot : Visible dst) (hdst : m dst = (q : ℤ)) (hone : m 28 = 1)
    (hz : m 6 = 0) (hc : m 4 = (k : ℤ)) (hk : k ≤ N) :
    ∃ n, Run I l s w (.loop 4 (line [.bin 4 .sub 4 28, .bin 14 .add dst 4, .store 14 6]))
        m n (56*k+3) ∧
      (∀ i < k, n (q+i) = 0) ∧ Frame 4 q k m n := by
  have hw := hs.visible
  have hlo := hs.1
  induction k generalizing m with
  | zero => exact ⟨m, .stop (by omega) hc, by simp, fun _ _ _ => rfl⟩
  | succ k ih =>
    have hidx := hs.seg.index hk
    have hds := hslot.2
    let x := Ram.set m 4 (k : ℤ)
    let y := Ram.set x 14 (↑(q+k : ℕ))
    let z := Ram.set y (q+k) 0
    have h₁ : Run I l s w (.atom (.bin 4 .sub 4 28)) m x 16 :=
      run_bin _ (by omega) (by omega) (by omega)
        (by rw [Op.eval,hc,hone]; omega) (by rw [Int.natAbs_natCast]; omega)
    have hxp : x dst = (q : ℤ) :=
      (set_ne _ _ (by have := hslot.1; omega : dst ≠ 4)).trans hdst
    have h₂ : Run I l s w (.atom (.bin 14 .add dst 4)) x y 16 :=
      run_bin _ (by omega) (by omega) (by omega)
        (by rw [Op.eval,hxp,show x 4 = _ from set_same _ _ _,Int.natCast_add])
        (by rw [Int.natAbs_natCast]; omega)
    have h₃ : Run I l s w (.atom (.store 14 6)) y z 16 :=
      run_store (by omega) (by omega) hidx (set_same _ _ _)
        (by simp [y,x,Ram.set,hz]) (Nat.zero_le _)
    have hstep : Run I l s w (line [.bin 4 .sub 4 28, .bin 14 .add dst 4, .store 14 6]) m z 52 :=
      .seq h₁ (.seq h₂ (.seq h₃ .skip))
    have hf : ∀ i, i ≠ 4 → i ≠ 14 → i ≠ q+k → z i = m i :=
      fun i h₄ h₁₄ h => (set_ne _ _ h).trans ((set_ne _ _ h₁₄).trans (set_ne _ _ h₄))
    have hcur : z 4 = (k : ℤ) := (set_ne _ _ (by omega : 4 ≠ q+k)).trans
      ((set_ne _ _ (by decide : 4 ≠ 14)).trans (set_same _ _ _))
    have hds' := hslot.1
    obtain ⟨n, hr, hn, hg⟩ := ih
      ((hf _ (by omega) (by omega) (by omega)).trans hdst)
      ((hf _ (by omega) (by omega) (by omega)).trans hone)
      ((hf _ (by omega) (by omega) (by omega)).trans hz) hcur (by omega)
    rw [show 56*(k+1)+3 = 52+(56*k+3)+4 by omega]
    refine ⟨n, .next (by omega) (by omega) hstep hr, ?_, ?_⟩
    · intro i hi
      by_cases h : i = k
      · subst i; exact (hg.high (by omega) (.inr le_rfl)).trans (set_same _ _ _)
      · exact hn i (by omega)
    · intro i hi ho
      unfold Outside at ho
      exact (hg i hi (by unfold Outside; omega)).trans (hf _ (by omega) (by omega) (by omega))

theorem wipe_run (hs : Buffer s q N) (hsw : s ≤ w)
    (hslot : Visible dst) (hdst : m dst = (q : ℤ)) (hone : m 28 = 1)
    (hc : m 20 = (N : ℤ)) :
    ∃ n, Run I l s w (wipe dst) m n (39+56*N) ∧
      (∀ i < N, n (q+i) = 0) ∧ Frame 4 q N m n := by
  have hw := hs.visible
  have hN := hs.2
  let x := Ram.set m 4 (N : ℤ)
  let y := Ram.set x 6 0
  have h₁ : Run I l s w (.atom (.copy 4 20)) m x 16 :=
    run_copy (by omega) (by omega) hc (by rw [Int.natAbs_natCast]; omega)
  have h₂ : Run I l s w (.atom (.const 6 0)) x y 16 :=
    run_const (by omega) (Nat.zero_le _)
  have hstart : Run I l s w (line [.copy 4 20,.const 6 0]) m y 35 :=
    .seq h₁ (.seq h₂ .skip)
  have hf : Fixed 4 16 m y :=
    (Fixed.update _ _ (by decide : 4 ≤ 4) (by decide : 4 < 16)).trans
      (Fixed.update _ _ (by decide : 4 ≤ 6) (by decide : 6 < 16))
  obtain ⟨n, hr, hv, hg⟩ := wipe_loop (I := I) (l := l) hs hsw hslot
    ((hf _ hslot.1).trans hdst) ((hf.high (by decide : 16 ≤ 28)).trans hone)
    (set_same _ _ _) (k := N) (by simp [y,x,Ram.set]) le_rfl
  rw [show 39+56*N = 35+(56*N+3)+1 by omega]
  exact ⟨n, .seq hstart hr, hv, (hf.frame _ _).trans hg⟩

theorem frame_visible {i : ℕ} (hf : Frame 4 q N m n) (hq : 29 ≤ q) (hi : Visible i) :
    n i = m i := hf _ hi.1 (.inl (hi.2.trans_le hq))

theorem expand_run {x : Vec a d} {X : ℕ}
    (h : Move .pad e d s w src dst p q) (hsrc : m src = (p : ℤ)) (hdst : m dst = (q : ℤ))
    (hd : m 0 = (d : ℤ)) (hone : m 28 = 1)
    (hlen : Visible len) (hc : m len = (↑(a^d : ℕ))) (hn : m 20 = (↑(R^d : ℕ)))
    (hx : Placed m p x) (hv : Bounded x X) (hw : X ≤ w) :
    ∃ n, Run I l s w (expand e src dst len) m n (expandCost R a d) ∧
      Placed n q (widen e x) ∧ Frame 4 q (R^d) m n := by
  obtain ⟨y, h₁, hz, hf⟩ := wipe_run (I := I) (l := l) h.toBuf h.words h.toSlot hdst hone hn
  have he : ∀ j < a^d, y (p+j) = m (p+j) :=
    fun j hj => hf.high (h.fromBuf.seg.upper _) (h.apart _ hj)
  have hy := hx.move he
  have hm : Readable .pad e d w src dst p q y := by
    refine ⟨(frame_visible hf h.toBuf.1 h.fromSlot).trans hsrc,
      (frame_visible hf h.toBuf.1 h.toSlot).trans hdst,
      (frame_visible hf h.toBuf.1 ⟨.inl (by decide), by decide⟩).trans hd,
      (frame_visible hf h.toBuf.1 ⟨.inr (by decide), by decide⟩).trans hone, ?_⟩
    intro i
    rw [fromIx, hy i]
    exact (hv _).trans hw
  obtain ⟨n, h₂, hresult, hg⟩ := transfer_run (I := I) (l := l) h hm hlen
    ((frame_visible hf h.toBuf.1 hlen).trans hc)
  refine ⟨n, .seq h₁ h₂, ?_, ?_⟩
  · intro j
    by_cases hmem : ∃ i, spread e d i = j
    · obtain ⟨i, rfl⟩ := hmem
      rw [widen, Denom.pad_at]
      exact (hresult i).trans (hy i)
    · have hmiss : ∀ i, spread e d i ≠ j := fun i hi => hmem ⟨i,hi⟩
      rw [widen, Denom.pad_zero _ _ hmiss]
      apply (hg _ (.inr (h.toBuf.seg.upper _)) ?_).trans (hz _ (offset_lt _))
      intro i hi
      exact hmiss i (offset_injective (Nat.add_left_cancel hi).symm)
  · apply hf.trans
    intro i hi ho
    apply hg i hi
    intro j
    have hix : toIx .pad e j < R^d := toIx_lt .pad e j
    change Outside i q (R^d) at ho
    unfold Outside at ho
    omega

end Word3.Stream
