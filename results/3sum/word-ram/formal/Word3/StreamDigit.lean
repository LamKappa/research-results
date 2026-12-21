import Word3.StreamCode

/-! Literal per-digit dispatch and a single charged conversion step. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l a R d u v : ℕ} {e : Fin a ↪ Fin R}

theorem radix_le (e : Fin a ↪ Fin R) : a ≤ R := by
  simpa using Fintype.card_le_of_injective e e.injective

theorem lookupStep_run (hs : 29 ≤ s) (hw : R ≤ w)
    (hk : (m 12).natAbs ≤ w) (i j : Fin a) (hi : m 11 = (i.val : ℤ)) :
    ∃ n, Run I l s w (lookupStep e j) m n 53 ∧
      n 12 = (if i = j then ((e i).val : ℤ) else m 12) ∧ Fixed 12 14 m n := by
  have ha := radix_le e
  let z := Ram.set m 13 (j.val : ℤ)
  let y := Ram.set z 13 (if i = j then 1 else 0)
  have h₁ : Run I l s w (.atom (.const 13 (j.val : ℤ))) m z 16 :=
    run_nat (by omega) (by omega)
  have h₂ : Run I l s w (.atom (.bin 13 .eq 11 13)) z y 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [z, Ram.set, Op.eval, hi, Fin.ext_iff])
      (by split <;> simp; omega)
  have hf : Fixed 12 14 m y :=
    (Fixed.update _ _ (by decide : 12 ≤ 13) (by decide : 13 < 14)).trans
      (Fixed.update _ _ (by decide : 12 ≤ 13) (by decide : 13 < 14))
  let f := if i = j then ((e i).val : ℤ) else m 12
  let x := Ram.set y 12 f
  have h₃ : Run I l s w (.test 13 (.atom (.copy 12 12)) (.atom (.const 12 ((e j).val : ℤ))))
      y x 19 := by
    apply Run.test (by omega)
    by_cases h : i = j
    · have hflag : y 13 ≠ 0 := by simp [y, h]
      simp only [hflag, ↓reduceIte]
      subst j
      unfold x f
      simp only [↓reduceIte]
      exact run_nat (by omega) ((e i).isLt.le.trans hw)
    · have hflag : y 13 = 0 := by simp [y, h]
      simp only [hflag, ↓reduceIte]
      apply run_copy (by omega) (by omega)
      · simp [y, z, Ram.set, f, h]
      · simpa [f, h] using hk
  exact ⟨x, .seq h₁ (.seq h₂ h₃), set_same _ _ _, hf.trans
    (Fixed.update _ _ (by decide) (by decide))⟩

theorem lookup_run (hs : 29 ≤ s) (hw : R ≤ w)
    (hk : (m 12).natAbs ≤ w) (i : Fin a) (hi : m 11 = (i.val : ℤ)) (js : List (Fin a)) :
    ∃ n, Run I l s w (lookup e js) m n (54*js.length+1) ∧
      n 12 = (if i ∈ js then ((e i).val : ℤ) else m 12) ∧ Fixed 12 14 m n := by
  induction js generalizing m with
  | nil => exact ⟨m, .skip, by simp, Fixed.refl _ _ _⟩
  | cons j js ih =>
    obtain ⟨x, hr, hx, hf⟩ := lookupStep_run (e := e) (I := I) (l := l) hs hw hk i j hi
    have hcap : (x 12).natAbs ≤ w := by rw [hx]; split <;> omega
    obtain ⟨y, hg, hy, he⟩ := ih hcap ((hf.low (by decide : 11 < 12)).trans hi)
    rw [List.length_cons, show 54*(js.length+1)+1 = 53+(54*js.length+1)+1 by omega]
    refine ⟨y, .seq hr hg, ?_, hf.trans he⟩
    by_cases ht : i ∈ js <;> simp [hy, hx, ht]

structure DigitState (a R k q u v : ℕ) (m : Store) : Prop where
  input : m 5 = (q : ℤ)
  depth : m 6 = (k : ℤ)
  scale : m 7 = (u : ℤ)
  acc : m 8 = (v : ℤ)
  small : m 9 = (a : ℤ)
  rank : m 10 = (R : ℤ)
  one : m 28 = 1

theorem digit_run (hs : 29 ≤ s) (hw : R ≤ w) (e : Fin a ↪ Fin R)
    (x : Index a d) (i : Fin a) (hu : u*R ≤ w) (hv : v < u)
    (hx : offset (Fin.cons i x : Index a (d+1)) ≤ w) (hd : d ≤ w)
    (hstate : DigitState a R (d+1) (offset (Fin.cons i x : Index a (d+1))) u v m) :
    ∃ n, Run I l s w (digitStep e) m n (124+54*a) ∧
      DigitState a R d (offset x) (u*R) (v+u*(e i).val) n ∧ Fixed 5 16 m n ∧
      v+u*(e i).val < u*R := by
  have ha : 0 < a := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have he := (e i).isLt
  have heq : v+u*(e i).val < u*R := by
    have ht := Nat.mul_le_mul_left u he
    rw [Nat.mul_succ] at ht
    omega
  have hmod : offset (Fin.cons i x : Index a (d+1)) % a = i.val := by
    rw [offset_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hdiv : offset (Fin.cons i x : Index a (d+1)) / a = offset x := by
    rw [offset_cons, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hsmall : offset x ≤ w := hdiv ▸ (Nat.div_le_self _ a).trans hx
  have hra := radix_le e
  let z := Ram.set m 11 (i.val : ℤ)
  let y := Ram.set z 12 0
  have h₁ : Run I l s w (.atom (.bin 11 .mod 5 9)) m z 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, hstate.input, hstate.small]
          simp only [Int.natCast_eq_zero, ne_of_gt ha, ↓reduceIte, ← Int.natCast_emod, hmod])
      (by rw [Int.natAbs_natCast]; omega)
  have h₂ : Run I l s w (.atom (.const 12 0)) z y 16 := run_const (by omega) (Nat.zero_le _)
  have hf : Fixed 11 14 m y :=
    (Fixed.update _ _ (by decide : 11 ≤ 11) (by decide : 11 < 14)).trans
      (Fixed.update _ _ (by decide : 11 ≤ 12) (by decide : 12 < 14))
  have hhead : Run I l s w (line [.bin 11 .mod 5 9, .const 12 0]) m y 35 :=
    .seq h₁ (.seq h₂ .skip)
  obtain ⟨b, hr, hb, hg⟩ := lookup_run (I := I) (l := l) (e := e) (m := y) hs hw
    (by rw [show y 12 = 0 from set_same _ _ _]; exact Nat.zero_le _)
    i (by simp [y, z, Ram.set]) (List.finRange a)
  rw [List.length_finRange] at hr
  simp only [List.mem_finRange, ↓reduceIte] at hb
  have ht := hf.trans (hg.weaken (by decide : 11 ≤ 12) le_rfl)
  let b₁ := Ram.set b 12 (↑(u*(e i).val : ℕ))
  let b₂ := Ram.set b₁ 8 (↑(v+u*(e i).val : ℕ))
  let b₃ := Ram.set b₂ 5 (↑(offset x : ℕ))
  let b₄ := Ram.set b₃ 7 (↑(u*R : ℕ))
  let b₅ := Ram.set b₄ 6 (d : ℤ)
  have h₃ : Run I l s w (.atom (.bin 12 .mul 12 7)) b b₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval, hb, ht.low (by decide : 7 < 11), hstate.scale, Int.natCast_mul, mul_comm])
      (by rw [Int.natAbs_natCast]; omega)
  have h₄ : Run I l s w (.atom (.bin 8 .add 8 12)) b₁ b₂ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [b₁, Ram.set, Op.eval, ht.low (by decide : 8 < 11), hstate.acc])
      (by rw [Int.natAbs_natCast]; omega)
  have h₅ : Run I l s w (.atom (.bin 5 .div 5 9)) b₂ b₃ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp only [Op.eval, show b₂ 5 = _ from (show b₂ 5 = b 5 by simp [b₂,b₁,Ram.set]).trans
            ((ht.low (by decide : 5 < 11)).trans hstate.input),
          show b₂ 9 = _ from (show b₂ 9 = b 9 by simp [b₂,b₁,Ram.set]).trans
            ((ht.low (by decide : 9 < 11)).trans hstate.small), Int.natCast_eq_zero,
          ne_of_gt ha, ↓reduceIte, ← Int.natCast_ediv, hdiv])
      (by rwa [Int.natAbs_natCast])
  have h₆ : Run I l s w (.atom (.bin 7 .mul 7 10)) b₃ b₄ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [b₃,b₂,b₁,Ram.set, Op.eval, ht.low (by decide : 7 < 11),
        ht.low (by decide : 10 < 11), hstate.scale,hstate.rank])
      (by rwa [Int.natAbs_natCast])
  have h₇ : Run I l s w (.atom (.bin 6 .sub 6 28)) b₄ b₅ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by simp [b₄,b₃,b₂,b₁,Ram.set, Op.eval, ht.low (by decide : 6 < 11),
        ht.high (by decide : 14 ≤ 28), hstate.depth,hstate.one])
      (by rwa [Int.natAbs_natCast])
  have htail : Run I l s w (line [.bin 12 .mul 12 7, .bin 8 .add 8 12, .bin 5 .div 5 9,
      .bin 7 .mul 7 10, .bin 6 .sub 6 28]) b b₅ 86 :=
    .seq h₃ (.seq h₄ (.seq h₅ (.seq h₆ (.seq h₇ .skip))))
  have hdone := Run.seq hhead (Run.seq hr htail)
  rw [show 124+54*a = 35+((54*a+1)+86+1)+1 by omega]
  refine ⟨b₅, hdone, ?_, ?_, heq⟩
  · constructor <;> simp [b₅,b₄,b₃,b₂,b₁,Ram.set, ht.low (by decide : 9 < 11),
      ht.low (by decide : 10 < 11), ht.high (by decide : 14 ≤ 28), hstate.small,
      hstate.rank,hstate.one]
  · intro k hk
    exact (set_ne _ _ (by omega : k ≠ 6)).trans ((set_ne _ _ (by omega : k ≠ 7)).trans
      ((set_ne _ _ (by omega : k ≠ 5)).trans ((set_ne _ _ (by omega : k ≠ 8)).trans
        ((set_ne _ _ (by omega : k ≠ 12)).trans (ht _ (by omega))))))

end Word3.Stream
