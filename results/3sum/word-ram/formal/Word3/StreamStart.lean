import Word3.StreamPad

/-! Derive all four lengths from the runtime depth. Fixed compiler
    parameters are the radices. No precomputed powers are required. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l a b c R d k j F : ℕ}

def Public (i : ℕ) := i < 4 ∨ (16 ≤ i ∧ i < 20) ∨ 29 ≤ i
def Protected (m n : Store) := ∀ i, Public i → n i = m i

theorem Protected.trans {z : Store} (h : Protected m n) (g : Protected n z) :
    Protected m z := fun _ hi => (g _ hi).trans (h _ hi)

structure Sizes (R a b c j : ℕ) (m : Store) : Prop where
  big : m 20 = (↑(R^j : ℕ))
  left : m 21 = (↑(a^j : ℕ))
  right : m 22 = (↑(b^j : ℕ))
  out : m 23 = (↑(c^j : ℕ))
  one : m 28 = 1

structure Init (R a b c k j : ℕ) (m : Store) : Prop extends Sizes R a b c j m where
  remain : m 4 = (k : ℤ)
  rank : m 5 = (R : ℤ)
  radixA : m 6 = (a : ℤ)
  radixB : m 7 = (b : ℤ)
  radixC : m 8 = (c : ℤ)

def powerStep : Code := line [.bin 20 .mul 20 5, .bin 21 .mul 21 6, .bin 22 .mul 22 7,
  .bin 23 .mul 23 8, .bin 4 .sub 4 28]

structure SizesFit (s w R a b c d : ℕ) : Prop where
  addr : s ≤ w
  space : 29 ≤ s
  large : 1 < R
  left : a ≤ R
  right : b ≤ R
  out : c ≤ R
  rank : R ≤ w
  length : R^d ≤ w

theorem power_step (hs : SizesFit s w R a b c d)
    (hm : Init R a b c (k+1) j m) (hdepth : k+1+j = d) :
    ∃ n, Run I l s w powerStep m n 86 ∧ Init R a b c k (j+1) n ∧ Protected m n := by
  have hh := hs.space
  have hR := hs.large
  have hmax := (Nat.pow_le_pow_right (n := R) (by omega)
    (show j+1 ≤ d by omega)).trans hs.length
  have hA := (Nat.pow_le_pow_left hs.left (j+1)).trans hmax
  have hB := (Nat.pow_le_pow_left hs.right (j+1)).trans hmax
  have hC := (Nat.pow_le_pow_left hs.out (j+1)).trans hmax
  have hd := (fit_depth hR _).trans hs.length
  let z₁ := Ram.set m 20 (↑(R^(j+1) : ℕ))
  let z₂ := Ram.set z₁ 21 (↑(a^(j+1) : ℕ))
  let z₃ := Ram.set z₂ 22 (↑(b^(j+1) : ℕ))
  let z₄ := Ram.set z₃ 23 (↑(c^(j+1) : ℕ))
  let z₅ := Ram.set z₄ 4 (k : ℤ)
  have h₁ : Run I l s w (.atom (.bin 20 .mul 20 5)) m z₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, hm.big, hm.rank, Nat.pow_succ, Int.natCast_mul]) (by rwa [Int.natAbs_natCast])
  have h₂ : Run I l s w (.atom (.bin 21 .mul 21 6)) z₁ z₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [z₁,Ram.set,Op.eval,hm.left,hm.radixA,pow_succ]) (by rwa [Int.natAbs_natCast])
  have h₃ : Run I l s w (.atom (.bin 22 .mul 22 7)) z₂ z₃ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [z₂,z₁,Ram.set,Op.eval,hm.right,hm.radixB,pow_succ]) (by rwa [Int.natAbs_natCast])
  have h₄ : Run I l s w (.atom (.bin 23 .mul 23 8)) z₃ z₄ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [z₃,z₂,z₁,Ram.set,Op.eval,hm.out,hm.radixC,pow_succ]) (by rwa [Int.natAbs_natCast])
  have h₅ : Run I l s w (.atom (.bin 4 .sub 4 28)) z₄ z₅ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [z₄,z₃,z₂,z₁,Ram.set,Op.eval,hm.remain,hm.one]) (by rw [Int.natAbs_natCast]; omega)
  have hf : ∀ i, i ≠ 4 → i < 20 ∨ 24 ≤ i → z₅ i = m i := by
    intro i hi hj
    exact (set_ne _ _ hi).trans ((set_ne _ _ (by omega : i ≠ 23)).trans
      ((set_ne _ _ (by omega : i ≠ 22)).trans ((set_ne _ _ (by omega : i ≠ 21)).trans
        (set_ne _ _ (by omega : i ≠ 20)))))
  refine ⟨z₅, .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq h₅ .skip)))), ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, (hf _ (by decide) (by decide)).trans hm.one⟩,
      set_same _ _ _, (hf _ (by decide) (by decide)).trans hm.rank,
      (hf _ (by decide) (by decide)).trans hm.radixA,
      (hf _ (by decide) (by decide)).trans hm.radixB,
      (hf _ (by decide) (by decide)).trans hm.radixC⟩ <;>
      simp [z₅,z₄,z₃,z₂,z₁,Ram.set]
  · intro i hi
    unfold Public at hi
    exact hf i (by omega) (by omega)

theorem power_loop (hs : SizesFit s w R a b c d)
    (hm : Init R a b c k j m) (hd : k+j = d) :
    ∃ n, Run I l s w (.loop 4 powerStep) m n (90*k+3) ∧ Sizes R a b c d n ∧ Protected m n := by
  have hh := hs.space
  induction k generalizing m j with
  | zero =>
    rw [Nat.zero_add] at hd
    subst j
    exact ⟨m, .stop (by omega) hm.remain, hm.toSizes, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨x,h₁,hx,hf⟩ := power_step (I := I) (l := l) hs hm hd
    obtain ⟨y,h₂,hy,hg⟩ := ih hx (by omega)
    have hmore : m 4 ≠ 0 := by rw [hm.remain]; omega
    rw [show 90*(k+1)+3 = 86+(90*k+3)+4 by omega]
    exact ⟨y, .next (by omega) hmore h₁ h₂, hy, hf.trans hg⟩

def startup (R a b c : ℕ) : Code :=
  line [.const 20 1, .const 21 1, .const 22 1, .const 23 1, .copy 4 0,
    .const 5 (R : ℤ), .const 6 (a : ℤ), .const 7 (b : ℤ), .const 8 (c : ℤ), .const 28 1]

theorem startup_run (hs : SizesFit s w R a b c d) (hd : m 0 = (d : ℤ)) :
    ∃ n, Run I l s w (startup R a b c) m n 171 ∧ Init R a b c d 0 n ∧ Protected m n := by
  have h := hs.space
  have hw : 1 ≤ w := by have := hs.addr; omega
  have hd' := (fit_depth hs.large d).trans hs.length
  let z₁ := Ram.set m 20 1
  let z₂ := Ram.set z₁ 21 1
  let z₃ := Ram.set z₂ 22 1
  let z₄ := Ram.set z₃ 23 1
  let z₅ := Ram.set z₄ 4 (d : ℤ)
  let z₆ := Ram.set z₅ 5 (R : ℤ)
  let z₇ := Ram.set z₆ 6 (a : ℤ)
  let z₈ := Ram.set z₇ 7 (b : ℤ)
  let z₉ := Ram.set z₈ 8 (c : ℤ)
  let z := Ram.set z₉ 28 1
  have h₁ : Run I l s w (.atom (.const 20 1)) m z₁ 16 := run_const (by omega) hw
  have h₂ : Run I l s w (.atom (.const 21 1)) z₁ z₂ 16 := run_const (by omega) hw
  have h₃ : Run I l s w (.atom (.const 22 1)) z₂ z₃ 16 := run_const (by omega) hw
  have h₄ : Run I l s w (.atom (.const 23 1)) z₃ z₄ 16 := run_const (by omega) hw
  have hf : Fixed 20 24 m z₄ := by
    intro i hi
    exact (set_ne _ _ (by omega : i ≠ 23)).trans
      ((set_ne _ _ (by omega : i ≠ 22)).trans ((set_ne _ _ (by omega : i ≠ 21)).trans
        (set_ne _ _ (by omega : i ≠ 20))))
  have h₅ : Run I l s w (.atom (.copy 4 0)) z₄ z₅ 16 :=
    run_copy (by omega) (by omega) ((hf.low (by decide : 0 < 20)).trans hd)
      (by rwa [Int.natAbs_natCast])
  have h₆ : Run I l s w (.atom (.const 5 (R : ℤ))) z₅ z₆ 16 := run_nat (by omega) hs.rank
  have h₇ : Run I l s w (.atom (.const 6 (a : ℤ))) z₆ z₇ 16 :=
    run_nat (by omega) (hs.left.trans hs.rank)
  have h₈ : Run I l s w (.atom (.const 7 (b : ℤ))) z₇ z₈ 16 :=
    run_nat (by omega) (hs.right.trans hs.rank)
  have h₉ : Run I l s w (.atom (.const 8 (c : ℤ))) z₈ z₉ 16 :=
    run_nat (by omega) (hs.out.trans hs.rank)
  have h₁₀ : Run I l s w (.atom (.const 28 1)) z₉ z 16 := run_const (by omega) hw
  refine ⟨z, .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq h₅ (.seq h₆
    (.seq h₇ (.seq h₈ (.seq h₉ (.seq h₁₀ .skip))))))))), ?_, ?_⟩
  · refine ⟨⟨?_, ?_, ?_, ?_, set_same _ _ _⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [z,z₉,z₈,z₇,z₆,z₅,z₄,z₃,z₂,z₁,Ram.set]
  · intro i hi
    unfold Public at hi
    exact (set_ne _ _ (by omega : i ≠ 28)).trans ((set_ne _ _ (by omega : i ≠ 8)).trans
      ((set_ne _ _ (by omega : i ≠ 7)).trans ((set_ne _ _ (by omega : i ≠ 6)).trans
        ((set_ne _ _ (by omega : i ≠ 5)).trans
          ((set_ne _ _ (by omega : i ≠ 4)).trans (hf _ (by omega)))))))

theorem start_run (hs : SizesFit s w R a b c d) (hd : m 0 = (d : ℤ))
    (hf : m 16 = (F : ℤ)) (hF : F ≤ w) :
    ∃ n, Run I l s w (start R a b c) m n (192+90*d) ∧ Sizes R a b c d n ∧
      n 24 = (F : ℤ) ∧ Protected m n := by
  obtain ⟨x, h₁, hx, h₁'⟩ := startup_run (I := I) (l := l) hs hd
  obtain ⟨y, h₂, hy, h₂'⟩ := power_loop (I := I) (l := l) hs hx rfl
  have hh := hs.space
  let n := Ram.set y 24 (F : ℤ)
  have hkeep := h₁'.trans h₂'
  have h₃ : Run I l s w (.atom (.copy 24 16)) y n 16 :=
    run_copy (by omega) (by omega) ((hkeep _ (by unfold Public; decide)).trans hf)
      (by rwa [Int.natAbs_natCast])
  have hrun := Run.seq h₁ (Run.seq h₂ h₃)
  rw [show 192+90*d = 171+((90*d+3)+16+1)+1 by omega]
  refine ⟨n, hrun, ?_, set_same _ _ _, ?_⟩
  · exact ⟨(set_ne _ _ (by decide : 20 ≠ 24)).trans hy.big,
      (set_ne _ _ (by decide : 21 ≠ 24)).trans hy.left,
      (set_ne _ _ (by decide : 22 ≠ 24)).trans hy.right,
      (set_ne _ _ (by decide : 23 ≠ 24)).trans hy.out,
      (set_ne _ _ (by decide : 28 ≠ 24)).trans hy.one⟩
  · intro i hi
    exact (set_ne _ _ (by unfold Public at hi; omega : i ≠ 24)).trans (hkeep _ hi)

end Word3.Stream
