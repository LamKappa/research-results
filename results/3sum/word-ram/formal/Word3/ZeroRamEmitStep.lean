import Word3.ZeroRamEmitData

/-! Uniform generator body and the two elementary execution lemmas. -/

namespace Word3.Zero.Low.Emit

open Word3.Ram Factor

variable {d j b p H dat S L A a R : ℕ} {m n : Store} {x : Digits d} {I : Store}

def emit (b p : ℕ) : Code :=
  .seq (.atom (.store (b+4) p)) (.atom (.bin (b+4) .add (b+4) (b+3)))

def update (side : Side) (p : ℕ) (q : Fin 6) : Code :=
  .seq ((mono side (p+3) q).code (p+4)) (.atom (.bin (p+4) .mul p (p+4)))

def visitTags (side : Side) (p : ℕ) (inner : Code) : List (Fin 6) → Code
  | [] => .skip
  | q :: qs => .seq (update side p q) (.seq inner (visitTags side p inner qs))

def advance (b p : ℕ) : Code :=
  .seq (.atom (.bin (p+2) .add (p+2) (b+2))) (.atom (.bin (p+1) .sub (p+1) (b+2)))

def body (side : Side) (b p : ℕ) (inner : Code) : Code :=
  .seq (.atom (.load (p+3) (p+2)))
    (.seq (visitTags side p inner (List.finRange 6)) (advance b p))

def produce (side : Side) (b : ℕ) : ℕ → ℕ → Code
  | p, 0 => emit b p
  | p, j+1 =>
    .seq (.atom (.copy (p+1) b)) (.seq (.atom (.copy (p+2) (b+1)))
      (.loop (p+1) (body side b p (produce side b (p+4) j))))

structure Region (b H dat S L A : ℕ) (x : Digits d) : Prop where
  space : dat+d ≤ S
  addresses : S ≤ L
  digits : ∀ i, (x i).natAbs ≤ A
  coeff : atomBound A ≤ L

def Standard (side : Side) (b p H dat S L A : ℕ) (x : Digits d)
    (I : Store) (R j : ℕ) (prog : Code) (budget : ℕ) : Prop :=
  ∀ m (a : ℕ), Environment b dat x m → m (b+4) = (a : ℤ) → H ≤ a →
    a+2*(values side x (m p) j).length ≤ dat →
    (m p).natAbs * atomBound A ^ j ≤ L →
    ∃ n t, Run I R S L prog m n t ∧ t ≤ budget ∧ Change b p H a (values side x (m p) j) m n

theorem emit_run {side : Side} (bounds : Region b H dat S L A x) (hb : b+4 < p)
    (hp : p+2 ≤ H) : Standard side b p H dat S L A x I R 0 (emit b p) 33 := by
  intro m a he hc ha hlen hbound
  rw [values_zero] at hlen ⊢
  simp only [List.length_cons, List.length_nil] at hlen
  simp only [pow_zero, mul_one] at hbound
  have hS := bounds.space
  have hL := bounds.addresses
  let y := set m a (m p)
  let store := Instr.store (b+4) p
  have hy : store.step I m = y := by
    simp [store, Instr.step, Instr.dest, Instr.value, hc, y]
  have h₁ : Run I R S L (.atom store) m y 16 := by
    rw [← hy]
    apply Run.atom
    · change b+4 < S ∧ p < S ∧ 0 ≤ m (b+4) ∧ (m (b+4)).toNat < S
      rw [hc, Int.toNat_natCast]
      omega
    · exact hbound
  let step := Instr.bin (b+4) .add (b+4) (b+3)
  have hv : Instr.value I y step = (↑(a+2 : ℕ)) := by
    change y (b+4) + y (b+3) = _
    rw [show y (b+4) = _ from (set_ne _ _ (by omega : b+4 ≠ a)).trans hc,
      show y (b+3) = _ from (set_ne _ _ (by omega : b+3 ≠ a)).trans he.two]
    omega
  let z := set y (b+4) (↑(a+2 : ℕ))
  have h₂ : Run I R S L (.atom step) y z 16 := by
    have hz : step.step I y = z := by rw [Instr.step, hv]; rfl
    rw [← hz]
    exact .atom ⟨by omega, by omega, by omega⟩ (by rw [hv, Int.natAbs_natCast]; omega)
  refine ⟨z, 33, .seq h₁ h₂, le_rfl, ⟨set_same _ _ _, ?_, ?_, ?_⟩⟩
  · exact ⟨(set_ne _ _ (by omega : a ≠ b+4)).trans (set_same _ _ _), trivial⟩
  · intro i hi hj
    exact (set_ne _ _ hj).trans (set_ne _ _ (by omega : i ≠ a))
  · intro i hi hj
    simp only [List.length_cons, List.length_nil] at hj
    exact (set_ne _ _ (by omega : i ≠ b+4)).trans (set_ne _ _ (by omega : i ≠ a))

theorem mono_height (side : Side) (p : ℕ) (q : Fin 6) :
    (mono side p q).height ≤ 2 := by
  cases side <;> fin_cases q <;> simp [mono, Expr.height]

theorem mono_work (side : Side) (p : ℕ) (q : Fin 6) :
    (mono side p q).work ≤ 50 := by
  cases side <;> fin_cases q <;> simp [mono, Expr.work]

theorem update_run {side : Side} {i : Fin d} (q : Fin 6) (bounds : Region b H dat S L A x)
    (hp : p+4*(j+1)+2 ≤ H) (hd : H ≤ dat)
    (hv : m (p+3) = x i) (hw : (m p).natAbs * atomBound A ^ (j+1) ≤ L) :
    ∃ n t, Run I R S L (update side p q) m n t ∧ t ≤ 67 ∧
      n (p+4) = m p * component side (x i) q ∧
      (n (p+4)).natAbs * atomBound A ^ j ≤ L ∧
      (∀ k ≤ p+3, n k = m k) ∧ (∀ k ≥ H, n k = m k) := by
  have hS := bounds.space
  have hh := mono_height side (p+3) q
  have hc := component_safe side A (x i) (bounds.digits i) q
  have hbound : (m p * component side (x i) q).natAbs * atomBound A ^ j ≤ L := by
    rw [Int.natAbs_mul, Nat.mul_assoc]
    rw [Nat.pow_succ'] at hw
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)).trans hw
  have hword : (m p * component side (x i) q).natAbs ≤ L := by
    have hz := Nat.mul_le_mul_left (m p * component side (x i) q).natAbs
      (Nat.one_le_pow j _ (atomBound_pos A))
    rw [Nat.mul_one] at hz
    exact hz.trans hbound
  obtain ⟨hsafe, hval⟩ := mono_spec (p := p+4) side q (by omega) hv (bounds.digits i) bounds.coeff
  obtain ⟨y, t, hy, ht, hres, hf⟩ := Expr.execute (I := I) (r := R)
    (s := H) hsafe (by omega)
  let z := set y (p+4) (m p * component side (x i) q)
  let prod := Instr.bin (p+4) .mul p (p+4)
  have hprod : Instr.value I y prod = m p * component side (x i) q := by
    change y p * y (p+4) = _
    rw [hf _ (by omega), hres, hval]
  have hrun : Run I R S L (.atom prod) y z 16 := by
    have he : prod.step I y = z := by rw [Instr.step, hprod]; rfl
    rw [← he]
    exact .atom ⟨by omega, by omega, by omega⟩ (by rwa [hprod])
  have hm := ht.trans (mono_work _ _ _)
  refine ⟨z, _, .seq (expand_space hy (by omega)) hrun, by omega, set_same _ _ _,
    by rw [show z (p+4) = _ from set_same _ _ _]; exact hbound, ?_, ?_⟩
  · intro k hk
    exact (set_ne _ _ (by omega : k ≠ p+4)).trans (hf k (by omega))
  · intro k hk
    exact (set_ne _ _ (by omega : k ≠ p+4)).trans (hy.outside hk)

end Word3.Zero.Low.Emit
