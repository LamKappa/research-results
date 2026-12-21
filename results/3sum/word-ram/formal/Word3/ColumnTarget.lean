import Word3.ColumnDigit

namespace Word3.Columns
open Word3.Ram Word3.Kron Word3.Carry

variable {I m : Store} {s w l z i k p d b : ℕ} {q : Pattern d}

theorem digit_loop (hb : 2 ≤ b) (hs : p+k ≤ s) (hlo : base ≤ p) (hw : s ≤ w)
    (hc : 2*b ≤ w) (hz : z ≤ w) (hq : carryWord q ≤ w)
    (h : DigitsState b z p i k q m) :
    ∃ n, Run I l s w (.loop 30 targetStep) m n (192*k+3) ∧
      (∀ j < k, n (p+j) = targetDigit b z q (i+j)) ∧ Guard p (p+k) m n := by
  have hlow : 64 ≤ p := hlo
  induction k generalizing p i m with
  | zero => exact ⟨m,.stop (by omega) h.remaining,by simp, Guard.refl _ _ _⟩
  | succ k ih =>
    obtain ⟨x,h₁,hx,hv,hf⟩ := digit_step (I := I) (l := l) (s := s)
      hb (by omega) hlo hw hc hz hq (by omega) h
    obtain ⟨n,h₂,hn,hg⟩ := ih (by omega) (by unfold base;omega) hx (by omega)
    have hmore : m 30 ≠ 0 := by rw [h.remaining];omega
    have hr := Run.next (by omega : 30 < s) hmore h₁ h₂
    rw [show 192*(k+1)+3 = 188+(192*k+3)+4 by omega,
      show p+(k+1) = p+1+k by omega]
    refine ⟨n,hr,?_,hf.next hg (by omega) (by omega)⟩
    intro j hj
    cases j with
    | zero => exact (hg p (.inr ⟨hlo,.inl (by omega)⟩)).trans hv
    | succ j =>
      rw [show p+j.succ=p+1+j by omega,show i+j.succ=i+1+j by omega]
      exact hn j (by omega)

variable {x : Instance} {κ n h H K col out g : ℕ} [NeZero p]

structure Limits (s w n κ b : ℕ) : Prop where
  addr : s ≤ w
  input : inputWords n ≤ w
  shift : 4*n^κ ≤ w
  base : 2*b ≤ w

theorem target_start (hx : Admissible x n κ g) (hw : Limits s w n κ b)
    (hs : targetAt (d+1) K+(d+1) ≤ s)
    (j : Fin x.c) (E : Rank.Dig p h)
    (hm : Params (d+1) b (p^h) (cellCount p h x.c) col out (carryWord q) (n^κ) n m)
    (hcell : m 21 = (cellID j E : ℤ))
    (hptr : m 23 = (targetAt (d+1) K : ℤ)) (hfit : Fits w m) :
    ∃ z, Run (x.tape n) (inputWords n) s w targetStart m z 120 ∧
      DigitsState b (shifted (2*n^κ) (x.C j)) (targetAt (d+1) K) 0 (d+1) q z ∧
      Guard (targetAt (d+1) K) (targetAt (d+1) K) m z := by
  obtain ⟨ha,hb'⟩ := read_target hx j
  obtain ⟨hz,hz'⟩ := shift_target hx j
  have hmax := hw.shift
  have hinput := hw.input
  have hlow : 64 ≤ targetAt (d+1) K :=
    Nat.le_add_right _ _
  have hpos : ((↑(p^h : ℕ)) : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.pow_pos (NeZero.pos _)).ne'
  let y₁ := Ram.set m 26 (j.val : ℤ)
  let y₂ := Ram.set y₁ 26 (↑(4+4*n+j.val : ℕ))
  let y₃ := Ram.set y₂ 31 (x.C j)
  let y₄ := Ram.set y₃ 31 (↑(shifted (2*n^κ) (x.C j)) : ℤ)
  let y₅ := Ram.set y₄ 32 (carryWord q : ℤ)
  let y₆ := Ram.set y₅ 33 0
  let y₇ := Ram.set y₆ 30 (↑(d+1 : ℕ))
  have h₁ : Run (x.tape n) (inputWords n) s w (.atom (.bin 26 .div 21 11)) m y₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hcell,hm.high,ite_eq_right hpos,←Int.natCast_ediv,cellID_div])
      (by rw [Int.natAbs_natCast]; omega)
  have h₂ : Run (x.tape n) (inputWords n) s w (.atom (.bin 26 .add 29 26)) y₁ y₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,show y₁ 29 = _ from (set_ne _ _ (by decide : 29 ≠ 26)).trans hm.input,
        show y₁ 26 = _ from set_same _ _ _,Int.natCast_add (4+4*n)])
      (by rw [Int.natAbs_natCast]; omega)
  have h₃ : Run (x.tape n) (inputWords n) s w (.atom (.input 31 26)) y₂ y₃ 16 := by
    let ins := Instr.input 31 26
    have hh : y₂ 26 = (↑(4+4*n+j.val : ℕ)) := set_same _ _ _
    have hval : ins.value (x.tape n) y₂ = x.C j := by
      change x.tape n (y₂ 26).toNat = _
      rwa [hh,Int.toNat_natCast]
    have hstep : ins.step (x.tape n) y₂ = y₃ := by rw [Instr.step,hval];rfl
    rw [← hstep]
    apply Run.atom
    · change 31 < s ∧ 26 < s ∧ 0 ≤ y₂ 26 ∧ (y₂ 26).toNat < inputWords n
      rw [hh, Int.toNat_natCast]
      omega
    · rw [hval]
      have := hx.valuesC j
      omega
  have h₄ : Run (x.tape n) (inputWords n) s w (.atom (.bin 31 .add 31 28)) y₃ y₄ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [Op.eval,y₃,y₂,y₁,Ram.set,hm.shift,hz])
      (by rw [Int.natAbs_natCast]; omega)
  have h₅ : Run (x.tape n) (inputWords n) s w (.atom (.copy 32 14)) y₄ y₅ 16 :=
    run_copy (by omega) (by omega) (by simp [y₄,y₃,y₂,y₁,Ram.set,hm.mask])
      (by rw [← hm.mask]; exact hfit _)
  have h₆ : Run (x.tape n) (inputWords n) s w (.atom (.const 33 0)) y₅ y₆ 16 :=
    run_const (by omega) (Nat.zero_le _)
  have h₇ : Run (x.tape n) (inputWords n) s w (.atom (.copy 30 16)) y₆ y₇ 16 :=
    run_copy (by omega) (by omega) (by simp [y₆,y₅,y₄,y₃,y₂,y₁,Ram.set,hm.dim])
      (by rw [← hm.dim];exact hfit _)
  have hf : ∀ k, k ≠ 26 → k < 30 ∨ 34 ≤ k → y₇ k = m k := by
    intro k hi hj
    exact (set_ne _ _ (by omega : k ≠ 30)).trans ((set_ne _ _ (by omega : k ≠ 33)).trans
      ((set_ne _ _ (by omega : k ≠ 32)).trans ((set_ne _ _ (by omega : k ≠ 31)).trans
        ((set_ne _ _ (by omega : k ≠ 31)).trans ((set_ne _ _ hi).trans (set_ne _ _ hi))))))
  refine ⟨y₇,.seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq h₅ (.seq h₆ (.seq h₇ .skip)))))),
    ⟨(hf _ (by decide) (by decide)).trans hm.one,(hf _ (by decide) (by decide)).trans hm.two,
      (hf _ (by decide) (by decide)).trans hm.radix,(hf _ (by decide) (by decide)).trans hptr,
      set_same _ _ _,?_,?_,?_⟩,?_⟩
  · simp [y₇,y₆,y₅,y₄,Ram.set]
  · simp [y₇,y₆,y₅,Ram.set]
  · simp [y₇,y₆,Ram.set,atPos]
  · intro k hk
    unfold stable base at hk
    exact hf k (by omega) (by omega)

theorem target_run (hx : Admissible x n κ g) (hw : Limits s w n κ b)
    (hs : targetAt (d+1) K+(d+1) ≤ s) (hb : 2 ≤ b)
    (j : Fin x.c) (E : Rank.Dig p h)
    (hm : Params (d+1) b (p^h) (cellCount p h x.c) col out (carryWord q) (n^κ) n m)
    (hcell : m 21 = (cellID j E : ℤ))
    (hptr : m 23 = (targetAt (d+1) K : ℤ)) (hfit : Fits w m) :
    ∃ z, Run (x.tape n) (inputWords n) s w target m z (targetTime (d+1)) ∧
      (∀ i : Fin (d+1), z (targetAt (d+1) K+i.val) = Cell.tgt b (n^κ) (x.C j) q i) ∧
      Guard (targetAt (d+1) K) (endAt (d+1) K) m z := by
  obtain ⟨y,h₁,hy,hf⟩ := target_start hx hw hs j E hm hcell hptr hfit
  have hlo : base ≤ targetAt (d+1) K := Nat.le_add_right _ _
  have hmask : carryWord q ≤ w := by
    have hm' := hfit 14
    rwa [hm.mask,Int.natAbs_natCast] at hm'
  obtain ⟨z,h₂,hz,hg⟩ := digit_loop (I := x.tape n) (l := inputWords n) hb hs hlo hw.addr
    hw.base ((shift_target hx j).2.trans hw.shift) hmask hy
  have hr := Run.seq h₁ h₂
  rw [show targetTime (d+1) = 120+(192*(d+1)+3)+1 by unfold targetTime;omega]
  refine ⟨z,hr,?_,?_⟩
  · intro i
    rw [hz i.val i.isLt,Nat.zero_add]
    rfl
  · rw [(base_lt _ _).2.2]
    exact hf.next hg le_rfl (Nat.le_add_right _ _)

end Word3.Columns
