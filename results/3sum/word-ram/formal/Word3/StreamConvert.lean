import Word3.StreamDigit

/-! A compact index held in one word is converted by d actual digit steps. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l a R d u v : ℕ} {e : Fin a ↪ Fin R}

theorem convert_loop (hs : 29 ≤ s) (hR : 1 < R) (hw : R ≤ w)
    (e : Fin a ↪ Fin R) (x : Index a d) (hu : u*R^d ≤ w) (hv : v < u)
    (hstate : DigitState a R d (offset x) u v m) :
    ∃ n, Run I l s w (.loop 6 (digitStep e)) m n (d*digitCost a+3) ∧
      n 8 = (↑(v+u*offset (spread e d x) : ℕ)) ∧ Fixed 5 16 m n := by
  induction d generalizing u v m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_add]
    exact ⟨m, .stop (by omega) hstate.depth, by simpa [offset] using hstate.acc,
      Fixed.refl _ _ _⟩
  | succ d ih =>
    let i := x 0
    let y := Fin.tail x
    have he : x = (Fin.cons i y : Index a (d+1)) := (Fin.cons_self_tail x).symm
    rw [he] at hstate ⊢
    have hh : R^(d+1) ≤ w := by
      have h := Nat.mul_le_mul_right (R^(d+1)) (show 1 ≤ u by omega)
      rw [Nat.one_mul] at h
      exact h.trans hu
    have hx : offset (Fin.cons i y : Index a (d+1)) ≤ w :=
      (offset_lt _).le.trans ((Nat.pow_le_pow_left (radix_le e) _).trans hh)
    have hd : d+1 ≤ w := (fit_depth hR _).trans hh
    rw [Nat.pow_succ', ← Nat.mul_assoc] at hu
    have hu' : u*R ≤ w := by
      have h := Nat.mul_le_mul_left (u*R) (Nat.one_le_pow d R (by omega))
      rw [Nat.mul_one] at h
      exact h.trans hu
    obtain ⟨z, hz, hstate', hf, hv'⟩ := digit_run (I := I) (l := l)
      hs hw e y i hu' hv hx (by omega) hstate
    obtain ⟨n, hn, hvalue, hg⟩ := ih y hu hv' hstate'
    have hmore : m 6 ≠ 0 := by rw [hstate.depth]; omega
    have hrun := Run.next (by omega : 6 < s) hmore hz hn
    rw [Nat.succ_mul, show d*digitCost a + digitCost a + 3 =
      (124+54*a) + (d*digitCost a+3) + 4 by unfold digitCost; omega]
    refine ⟨n, hrun, ?_, hf.trans hg⟩
    rw [hvalue, spread_cons, offset_cons]
    congr 1
    ring

theorem translate_run (hs : 29 ≤ s) (hR : 1 < R) (hw : R ≤ w) (hpow : R^d ≤ w)
    (e : Fin a ↪ Fin R) (x : Index a d)
    (hd : m 0 = (d : ℤ)) (hx : m 4 = (offset x : ℤ)) (hone : m 28 = 1) :
    ∃ n, Run I l s w (translate e) m n (translateCost a d) ∧
      n 8 = (offset (spread e d x) : ℤ) ∧ Fixed 5 16 m n := by
  have hx' := (offset_lt x).le.trans ((Nat.pow_le_pow_left (radix_le e) _).trans hpow)
  have hd' := (fit_depth hR _).trans hpow
  let m₁ := Ram.set m 5 (offset x : ℤ)
  let m₂ := Ram.set m₁ 6 (d : ℤ)
  let m₃ := Ram.set m₂ 7 1
  let m₄ := Ram.set m₃ 8 0
  let m₅ := Ram.set m₄ 9 (a : ℤ)
  let m₆ := Ram.set m₅ 10 (R : ℤ)
  have h₁ : Run I l s w (.atom (.copy 5 4)) m m₁ 16 :=
    run_copy (by omega) (by omega) hx (by rwa [Int.natAbs_natCast])
  have h₂ : Run I l s w (.atom (.copy 6 0)) m₁ m₂ 16 :=
    run_copy (by omega) (by omega) ((set_ne _ _ (by decide : 0 ≠ 5)).trans hd)
      (by rwa [Int.natAbs_natCast])
  have h₃ : Run I l s w (.atom (.const 7 1)) m₂ m₃ 16 :=
    run_const (by omega) (by change 1 ≤ w; omega)
  have h₄ : Run I l s w (.atom (.const 8 0)) m₃ m₄ 16 :=
    run_const (by omega) (Nat.zero_le _)
  have h₅ : Run I l s w (.atom (.const 9 (a : ℤ))) m₄ m₅ 16 :=
    run_nat (by omega) ((radix_le e).trans hw)
  have h₆ : Run I l s w (.atom (.const 10 (R : ℤ))) m₅ m₆ 16 :=
    run_nat (by omega) hw
  have hinit : Run I l s w (line [.copy 5 4, .copy 6 0, .const 7 1, .const 8 0,
      .const 9 (a : ℤ), .const 10 (R : ℤ)]) m m₆ 103 :=
    .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ (.seq h₅ (.seq h₆ .skip)))))
  have hstate : DigitState a R d (offset x) 1 0 m₆ := by
    constructor <;> simp [m₆,m₅,m₄,m₃,m₂,m₁,Ram.set,hone]
  have hf : Fixed 5 16 m m₆ := by
    intro k hk
    exact (set_ne _ _ (by omega : k ≠ 10)).trans ((set_ne _ _ (by omega : k ≠ 9)).trans
      ((set_ne _ _ (by omega : k ≠ 8)).trans ((set_ne _ _ (by omega : k ≠ 7)).trans
        ((set_ne _ _ (by omega : k ≠ 6)).trans (set_ne _ _ (by omega : k ≠ 5))))))
  obtain ⟨n, hr, hv, hg⟩ := convert_loop (I := I) (l := l) (u := 1) (v := 0)
    hs hR hw e x (by simpa) (by decide) hstate
  rw [show translateCost a d = 103+(d*digitCost a+3)+1 by unfold translateCost; omega]
  exact ⟨n, .seq hinit hr, by simpa using hv, hf.trans hg⟩

end Word3.Stream
