import Word3.StreamPipelineRun

/-!
Runtime powers for the uniform scale. Both bases are fixed positive
integers. No exponent-sized literal or scale table is embedded in the code.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l base d e slot dst A B Y length p : ℕ}

def power (base slot dst : ℕ) : Code :=
  .seq (line [.const 4 1, .const 5 1, .const 6 (base : ℤ), .copy 7 slot])
    (.seq (.loop 7 (line [.bin 4 .mul 4 6, .bin 7 .sub 7 5])) (.atom (.copy dst 4)))

theorem power_run (hbase : 0 < base) (hs : 16 ≤ s) (hl : slot < s)
    (hex : slot < 4 ∨ 8 ≤ slot) (hdst : 8 ≤ dst) (hds : dst < s)
    (hslot : m slot = (d : ℤ)) (hd : d ≤ w) (hw : base ≤ w) (hpow : base^d ≤ w) :
    ∃ n, Run I l s w (power base slot dst) m n (90+39*d) ∧
      n dst = (↑(base^d : ℕ)) ∧ n 5 = 1 ∧
      (∀ i, i < 4 ∨ 8 ≤ i → i ≠ dst → n i = m i) := by
  let x₁ := Ram.set m 4 1
  let x₂ := Ram.set x₁ 5 1
  let x₃ := Ram.set x₂ 6 (base : ℤ)
  let x₄ := Ram.set x₃ 7 (d : ℤ)
  have h₁ : Run I l s w (.atom (.const 4 1)) m x₁ 16 :=
    run_const (by omega) (by change 1 ≤ w; omega)
  have h₂ : Run I l s w (.atom (.const 5 1)) x₁ x₂ 16 :=
    run_const (by omega) (by change 1 ≤ w; omega)
  have h₃ : Run I l s w (.atom (.const 6 (base : ℤ))) x₂ x₃ 16 :=
    run_nat (by omega) hw
  have hbase' : x₃ slot = (d : ℤ) :=
    (set_ne _ _ (by omega : slot ≠ 6)).trans ((set_ne _ _ (by omega : slot ≠ 5)).trans
      ((set_ne _ _ (by omega : slot ≠ 4)).trans hslot))
  have h₄ : Run I l s w (.atom (.copy 7 slot)) x₃ x₄ 16 :=
    run_copy (by omega) hl hbase' (by rwa [Int.natAbs_natCast])
  have hstart : Run I l s w (line [.const 4 1,.const 5 1,.const 6 (base : ℤ),.copy 7 slot])
      m x₄ 69 := .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ .skip)))
  have hx : x₄ 5 = 1 := by simp [x₄,x₃,x₂,Ram.set]
  obtain ⟨y,hr,hy,hf⟩ := pow_run (I := I) (r := l) (m := x₄) (a := 1) hs hbase
    (by simp [x₄,x₃,x₂,x₁,Ram.set]) hx (by simp [x₄,x₃,Ram.set]) (set_same _ _ _)
    (by simpa using hpow) hd
  rw [Nat.one_mul] at hy
  let z := Ram.set y dst (↑(base^d : ℕ))
  have hlast : Run I l s w (.atom (.copy dst 4)) y z 16 :=
    run_copy hds (by omega) hy (by rwa [Int.natAbs_natCast])
  have hrun := Run.seq hstart (Run.seq hr hlast)
  rw [show 90+39*d = 69+((39*d+3)+16+1)+1 by omega]
  refine ⟨z,hrun,set_same _ _ _, (set_ne _ _ (by omega : 5 ≠ dst)).trans
    ((hf _ (by decide) (by decide)).trans hx), ?_⟩
  intro i hi he
  exact (set_ne _ _ he).trans ((hf i (by omega) (by omega)).trans
    ((set_ne _ _ (by omega : i ≠ 7)).trans ((set_ne _ _ (by omega : i ≠ 6)).trans
      ((set_ne _ _ (by omega : i ≠ 5)).trans (set_ne _ _ (by omega : i ≠ 4))))))

def denominator (A B Y : ℕ) : Code :=
  .seq (power A 29 10) (.seq (power B 61 11) (.seq (power Y 61 12)
    (line [.bin 10 .mul 10 11, .bin 9 .mul 89 12])))

def scalar (A B d e : ℕ) := A^d*B^e

theorem denominator_run (hs : 97 ≤ s) (hA : 0 < A) (hB : 0 < B) (hY : 0 < Y)
    (h₁ : m 29 = (d : ℤ)) (h₂ : m 61 = (e : ℤ)) (h₃ : m 89 = (length : ℤ))
    (hd : d ≤ w) (he : e ≤ w)
    (ha : A ≤ w) (hb : B ≤ w) (hy : Y ≤ w) (hpow : Y^e ≤ w)
    (hh : scalar A B d e ≤ w) (hsize : length*Y^e ≤ w) :
    ∃ n, Run I l s w (denominator A B Y) m n (308+39*d+78*e) ∧
      n 9 = (↑(length*Y^e : ℕ)) ∧ n 10 = (scalar A B d e : ℤ) ∧
      n 5 = 1 ∧ Fixed 4 13 m n := by
  have hleft : A^d ≤ w := by
    have h := Nat.mul_le_mul_left (A^d) (Nat.one_le_pow e B hB)
    rw [Nat.mul_one] at h
    exact h.trans hh
  have hright : B^e ≤ w := by
    have h := Nat.mul_le_mul_right (B^e) (Nat.one_le_pow d A hA)
    rw [Nat.one_mul] at h
    exact h.trans hh
  obtain ⟨x₁,r₁,hx₁,_,hf₁⟩ := power_run (I := I) (l := l) (s := s) (dst := 10)
    hA (by omega) (by omega) (.inr (by decide)) (by decide) (by omega) h₁ hd ha hleft
  obtain ⟨x₂,r₂,hx₂,_,hf₂⟩ := power_run (I := I) (l := l) (s := s) (dst := 11) (slot := 61)
    hB (by omega) (by omega) (.inr (by decide)) (by decide) (by omega)
    ((hf₁ _ (by decide) (by decide)).trans h₂) he hb hright
  obtain ⟨x₃,r₃,hx₃,hone,hf₃⟩ := power_run (I := I) (l := l) (s := s) (dst := 12) (slot := 61)
    hY (by omega) (by omega) (.inr (by decide)) (by decide) (by omega)
    ((hf₂ _ (by decide) (by decide)).trans ((hf₁ _ (by decide) (by decide)).trans h₂)) he hy hpow
  have hf : Fixed 4 13 m x₃ := by
    intro i hi
    exact (hf₃ _ (by omega) (by omega)).trans ((hf₂ _ (by omega) (by omega)).trans
      (hf₁ _ (by omega) (by omega)))
  have hval₁ := (hf₃ 10 (by decide) (by decide)).trans ((hf₂ _ (by decide) (by decide)).trans hx₁)
  have hval₂ := (hf₃ 11 (by decide) (by decide)).trans hx₂
  let x₄ := Ram.set x₃ 10 (scalar A B d e : ℤ)
  let x₅ := Ram.set x₄ 9 (↑(length*Y^e : ℕ))
  have r₄ : Run I l s w (.atom (.bin 10 .mul 10 11)) x₃ x₄ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hval₁,hval₂,scalar,Int.natCast_mul]) (by rwa [Int.natAbs_natCast])
  have r₅ : Run I l s w (.atom (.bin 9 .mul 89 12)) x₄ x₅ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,show x₄ 89 = _ from (set_ne _ _ (by decide : 89 ≠ 10)).trans
          ((hf.high (by decide : 13 ≤ 89)).trans h₃),
        show x₄ 12 = _ from (set_ne _ _ (by decide : 12 ≠ 10)).trans hx₃,Int.natCast_mul])
      (by rwa [Int.natAbs_natCast])
  have hlast : Run I l s w (line [.bin 10 .mul 10 11,.bin 9 .mul 89 12]) x₃ x₅ 35 :=
    .seq r₄ (.seq r₅ .skip)
  have ht := Run.seq r₁ (Run.seq r₂ (Run.seq r₃ hlast))
  rw [show 308+39*d+78*e = 90+39*d+(90+39*e+(90+39*e+35+1)+1)+1 by omega]
  have hh' : Fixed 9 13 x₃ x₅ :=
    (Fixed.update _ _ (by decide : 9 ≤ 10) (by decide : 10 < 13)).trans
      (Fixed.update _ _ (by decide : 9 ≤ 9) (by decide : 9 < 13))
  exact ⟨x₅,ht,set_same _ _ _,(set_ne _ _ (by decide : 10 ≠ 9)).trans (set_same _ _ _),
    (hh'.low (by decide : 5 < 9)).trans hone,hf.trans (hh'.weaken (by decide) le_rfl)⟩

end Word3.Stream
