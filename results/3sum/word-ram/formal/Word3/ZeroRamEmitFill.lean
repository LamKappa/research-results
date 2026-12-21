import Word3.ZeroRamEmitRows

namespace Word3.Zero.Low.Emit

open Word3.Ram Packet

variable {d j b p H dat S L A a R J K : ℕ} {m : Store} {x : Digits d} {I : Store}

def fill (b p : ℕ) : List ℕ → Code
  | [] => .skip
  | j :: js => .seq (produce .target b p j)
    (.seq (.atom (.bin (b+4) .add (b+4) (b+2))) (fill b p js))

def rowBudget (d J : ℕ) := (33+80*J)*(6*d+1)^J

theorem rowBudget_bound (d : ℕ) (hj : j ≤ J) : steps d j ≤ rowBudget d J :=
  (steps_bound d j).trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by omega) hj))

theorem fill_run {js : List ℕ} {rs : Rows}
    (bounds : Region b H dat S L A x) (hb : b+4 < p) (hp : p+4*J+2 ≤ H)
    (hpow : atomBound A^J ≤ L) (hrows : aligned d J js rs)
    (he : Environment b dat x m) (hc : m (b+4) = (↑(a+2 : ℕ)))
    (hw : m p = 1) (ha : H ≤ a) (hs : a+(tape rs).length+2 ≤ dat)
    (ht : Has m a (tape rs)) :
    ∃ n t, Run I R S L (fill b p js) m n t ∧ t ≤ 1 + js.length*(rowBudget d J + 18) ∧
      Has n a (serialize (withCoeffs x js rs)) ∧ (∀ i ≥ H, i < a → n i = m i) := by
  have hS := bounds.space
  have hL := bounds.addresses
  induction hrows generalizing m a with
  | nil => exact ⟨m, 1, .skip, by simp, trivial, fun _ _ _ => rfl⟩
  | @cons j u js rs hj _ ih =>
    obtain ⟨hu, hj'⟩ := hj
    have hsp : Has m a (((u.length : ℤ) :: raw u) ++ tape rs) := ht
    obtain ⟨hhead, htail⟩ := hsp.split
    rw [List.length_cons, raw_length] at htail
    rw [tape_cons, List.length_cons, List.length_append, raw_length] at hs
    have hrow := produce_run (I := I) (R := R) (j := j) .target bounds hb (by omega)
    obtain ⟨x₁, t₁, hr₁, ht₁, h₁⟩ := hrow m (a+2) he hc (by omega)
      (by rw [values_length]; omega) (by
        rw [hw, Int.natAbs_one, Nat.one_mul]
        exact (Nat.pow_le_pow_right (atomBound_pos _) hj').trans hpow)
    rw [hw] at h₁
    have hdone := row_filled hu hhead ha h₁
    have hcur := h₁.cursor
    rw [values_length, ← hu] at hcur
    have hone := (h₁.low (b+2) (by omega) (by omega)).trans he.one
    let a' := a+(2*u.length+1)
    let next := Instr.bin (b+4) .add (b+4) (b+2)
    let x₂ := set x₁ (b+4) (↑(a'+2 : ℕ))
    have hval : Instr.value I x₁ next = (↑(a'+2 : ℕ)) := by
      change x₁ (b+4) + x₁ (b+2) = _
      rw [hcur, hone]
      unfold a'
      omega
    have hstep : Run I R S L (.atom next) x₁ x₂ 16 := by
      have hh : next.step I x₁ = x₂ := by rw [Instr.step, hval]; rfl
      rw [← hh]
      exact .atom ⟨by omega, by omega, by omega⟩
        (by rw [hval, Int.natAbs_natCast]; unfold a'; omega)
    have hf : ∀ i ≥ H, x₂ i = x₁ i := fun i hi => set_ne _ _ (by omega)
    have he₁ := h₁.environment he hb (by omega) (by rw [values_length]; omega)
    have he₂ : Environment b dat x x₂ := by
      exact ⟨(set_ne _ _ (by omega : b ≠ b+4)).trans he₁.dim,
        (set_ne _ _ (by omega : b+1 ≠ b+4)).trans he₁.src,
        (set_ne _ _ (by omega : b+2 ≠ b+4)).trans he₁.one,
        (set_ne _ _ (by omega : b+3 ≠ b+4)).trans he₁.two,
        fun i => (hf _ (by omega)).trans (he₁.digits i)⟩
    have hw₂ : x₂ p = 1 :=
      (set_ne _ _ (by omega : p ≠ b+4)).trans ((h₁.low _ le_rfl (by omega)).trans hw)
    have ht₂ : Has x₂ a' (tape rs) := by
      apply htail.move
      intro i hi
      exact (hf i (by omega)).trans (h₁.high i (by omega)
        (by rw [values_length]; omega))
    obtain ⟨x₃, t₃, hr₃, ht₃, hdone', hf'⟩ := ih he₂ (set_same _ _ _) hw₂
      (by unfold a'; omega) (by unfold a'; omega) ht₂
    refine ⟨x₃, _, .seq hr₁ (.seq hstep hr₃), ?_, ?_, ?_⟩
    · have hh := ht₁.trans (rowBudget_bound d hj')
      rw [List.length_cons, Nat.succ_mul]
      omega
    · change Has x₃ a ((((column x j u).length : ℤ) :: data (column x j u)) ++
        serialize (withCoeffs x js rs))
      have hl := congrArg List.length (column_parts (x := x) hu).1
      rw [List.length_map] at hl
      apply has_concat
      · apply has_before hdone
        intro i hi hj
        rw [List.length_cons, data_length, hl] at hj
        exact (hf' i (by omega) hj).trans (hf _ (by omega))
      · rw [List.length_cons, data_length, hl]
        exact hdone'
    · intro i hi hj
      exact (hf' i hi (by unfold a'; omega)).trans
        ((hf i hi).trans (h₁.high i hi (.inl (by omega))))

end Word3.Zero.Low.Emit
