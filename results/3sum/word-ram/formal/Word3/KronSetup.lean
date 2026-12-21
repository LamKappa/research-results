import Word3.KronMachine

/-! Compute the runtime length R^d and the stride R^d/R from d. -/

namespace Word3.Kron

open Word3.Ram

structure Registers (R N : ℕ) (m : Store) : Prop where
  size : m 4 = (N : ℤ)
  one : m 5 = 1
  radix : m 6 = (R : ℤ)
  stride : m 8 = (↑(N/R : ℕ))

variable {I m n : Store} {s w r R N k a d : ℕ}

theorem Registers.move (h : Registers R N m)
    (he : ∀ i, i < 9 → i ≠ 7 → n i = m i) : Registers R N n :=
  ⟨(he _ (by decide) (by decide)).trans h.size,
   (he _ (by decide) (by decide)).trans h.one,
   (he _ (by decide) (by decide)).trans h.radix,
   (he _ (by decide) (by decide)).trans h.stride⟩

theorem pow_run (hs : 16 ≤ s) (hr : 0 < R)
    (h₄ : m 4 = (a : ℤ)) (h₅ : m 5 = 1) (h₆ : m 6 = (R : ℤ)) (h₇ : m 7 = (k : ℤ))
    (hw : a*R^k ≤ w) (hk : k ≤ w) :
    ∃ n, Run I r s w (.loop 7 (line [.bin 4 .mul 4 6, .bin 7 .sub 7 5])) m n (39*k+3) ∧
      n 4 = (↑(a*R^k : ℕ)) ∧ (∀ i, i ≠ 4 → i ≠ 7 → n i = m i) := by
  induction k generalizing a m with
  | zero =>
    exact ⟨m, .stop (by omega) h₇, by simpa using h₄, fun _ _ _ => rfl⟩
  | succ k ih =>
    rw [Nat.pow_succ', ← Nat.mul_assoc] at hw
    have hw' : a*R ≤ w := by
      have h := Nat.mul_le_mul_left (a*R) (Nat.one_le_pow k R hr)
      rw [Nat.mul_one] at h
      exact h.trans hw
    let x := Ram.set m 4 (↑(a*R : ℕ))
    let y := Ram.set x 7 (k : ℤ)
    have h₁ : Run I r s w (.atom (.bin 4 .mul 4 6)) m x 16 :=
      run_bin _ (by omega) (by omega) (by omega)
        (by rw [Op.eval, h₄, h₆, Int.natCast_mul]) (by rwa [Int.natAbs_natCast])
    have h₂ : Run I r s w (.atom (.bin 7 .sub 7 5)) x y 16 :=
      run_bin _ (by omega) (by omega) (by omega)
        (by simp [x, Ram.set, Op.eval, h₇, h₅]) (by rw [Int.natAbs_natCast]; omega)
    have hf : ∀ i, i ≠ 4 → i ≠ 7 → y i = m i :=
      fun i hi hj => (set_ne _ _ hj).trans (set_ne _ _ hi)
    have hstep : Run I r s w (line [.bin 4 .mul 4 6, .bin 7 .sub 7 5]) m y 35 :=
      .seq h₁ (.seq h₂ .skip)
    obtain ⟨z, hz, hv, hg⟩ := ih (m := y) (a := a*R)
      ((set_ne _ _ (by decide : 4 ≠ 7)).trans (set_same _ _ _))
      ((hf _ (by decide) (by decide)).trans h₅) ((hf _ (by decide) (by decide)).trans h₆)
      (set_same _ _ _) hw (by omega)
    have hrun := Run.next (by omega : 7 < s) (by omega : m 7 ≠ 0) hstep hz
    rw [show 39*(k+1)+3 = 35+(39*k+3)+4 by omega, Nat.pow_succ', ← Nat.mul_assoc]
    exact ⟨z, hrun, hv, fun i hi hj => (hg i hi hj).trans (hf i hi hj)⟩

theorem setup_run (hs : 16 ≤ s) (hr : 1 < R) (hR : R ≤ w) (hN : R^d ≤ w)
    (hd : m 0 = (d : ℤ)) :
    ∃ n, Run I r s w (setup R) m n (109+39*d) ∧ Registers R (R^d) n ∧
      n 7 = (d : ℤ) ∧ Fixed 4 16 m n := by
  have hw : d ≤ w := Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left hr _).trans hN)
  let x₁ := Ram.set m 5 1
  let x₂ := Ram.set x₁ 6 (R : ℤ)
  let x₃ := Ram.set x₂ 4 1
  let x₄ := Ram.set x₃ 7 (d : ℤ)
  have h₁ : Run I r s w (.atom (.const 5 1)) m x₁ 16 :=
    run_const (by omega) (by change 1 ≤ w; omega)
  have h₂ : Run I r s w (.atom (.const 6 (R : ℤ))) x₁ x₂ 16 :=
    run_nat (by omega) hR
  have h₃ : Run I r s w (.atom (.const 4 1)) x₂ x₃ 16 :=
    run_const (by omega) (by change 1 ≤ w; omega)
  have h₄ : Run I r s w (.atom (.copy 7 0)) x₃ x₄ 16 :=
    run_copy (by omega) (by omega) (by simp [x₃, x₂, x₁, Ram.set, hd])
      (by rwa [Int.natAbs_natCast])
  have hstart : Run I r s w (line [.const 5 1,.const 6 (R : ℤ),.const 4 1,.copy 7 0]) m x₄ 69 :=
    .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ .skip)))
  have hf : Fixed 4 16 m x₄ :=
    (Fixed.update _ _ (by decide : 4 ≤ 5) (by decide : 5 < 16)).trans
      ((Fixed.update _ _ (by decide : 4 ≤ 6) (by decide : 6 < 16)).trans
        ((Fixed.update _ _ (by decide : 4 ≤ 4) (by decide : 4 < 16)).trans
          (Fixed.update _ _ (by decide : 4 ≤ 7) (by decide : 7 < 16))))
  have hw₅ : x₄ 5 = 1 := by simp [x₄, x₃, x₂, x₁, Ram.set]
  have hw₆ : x₄ 6 = (R : ℤ) := by simp [x₄, x₃, x₂, Ram.set]
  obtain ⟨y, hy, hsize, hg⟩ := pow_run (I := I) (r := r) (m := x₄) (w := w) (a := 1)
    (k := d) hs (by omega) (by simp [x₄, x₃, Ram.set]) hw₅ hw₆ (set_same _ _ _)
    (by simpa) hw
  rw [Nat.one_mul] at hsize
  have h₅ := (hg _ (by decide) (by decide)).trans hw₅
  have h₆ := (hg _ (by decide) (by decide)).trans hw₆
  have h₀ := (hg _ (by decide) (by decide)).trans ((hf.low (by decide : 0 < 4)).trans hd)
  let z := Ram.set y 8 (↑(R^d/R : ℕ))
  let n := Ram.set z 7 (d : ℤ)
  have hdiv : Run I r s w (.atom (.bin 8 .div 4 6)) y z 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp only [Op.eval, hsize, h₆, Int.natCast_ediv]
          split
          · omega
          · rfl)
      (by rw [Int.natAbs_natCast]; exact (Nat.div_le_self _ _).trans hN)
  have hcopy : Run I r s w (.atom (.copy 7 0)) z n 16 :=
    run_copy (by omega) (by omega) ((set_ne _ _ (by decide : 0 ≠ 8)).trans h₀)
      (by rwa [Int.natAbs_natCast])
  have hfinish : Run I r s w (line [.bin 8 .div 4 6,.copy 7 0]) y n 35 :=
    .seq hdiv (.seq hcopy .skip)
  have hp : Fixed 4 16 x₄ y := fun i hi => hg i (by omega) (by omega)
  have ht : Fixed 7 16 y n :=
    (Fixed.update _ _ (by decide : 7 ≤ 8) (by decide : 8 < 16)).trans
      (Fixed.update _ _ (by decide : 7 ≤ 7) (by decide : 7 < 16))
  have hrun := Run.seq hstart (Run.seq hy hfinish)
  rw [show 109+39*d = 69+(39*d+3+35+1)+1 by omega]
  exact ⟨n, hrun, ⟨(ht.low (by decide : 4 < 7)).trans hsize,
    (ht.low (by decide : 5 < 7)).trans h₅, (ht.low (by decide : 6 < 7)).trans h₆,
    (set_ne _ _ (by decide : 8 ≠ 7)).trans (set_same _ _ _)⟩, set_same _ _ _,
    hf.trans (hp.trans (ht.weaken (by decide) le_rfl))⟩

end Word3.Kron
