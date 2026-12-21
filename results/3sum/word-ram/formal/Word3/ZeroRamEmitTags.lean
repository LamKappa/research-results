import Word3.ZeroRamEmitStep

namespace Word3.Zero.Low.Emit

open Word3.Ram Factor

variable {d j b p H dat S L A a R cost : ℕ} {m : Store} {x : Digits d}
    {I : Store} {side : Side} {inner : Code}

theorem tags_run {i : Fin d} (ks : List (Fin 6)) (bounds : Region b H dat S L A x)
    (hb : b+4 < p) (hp : p+4*(j+1)+2 ≤ H)
    (ih : Standard side b (p+4) H dat S L A x I R j inner cost)
    (he : Environment b dat x m) (hc : m (b+4) = (a : ℤ)) (ha : H ≤ a)
    (hv : m (p+3) = x i) (hw : (m p).natAbs * atomBound A ^ (j+1) ≤ L)
    (hs : a+2*(tags side x (m p) j i ks).length ≤ dat) :
    ∃ n t, Run I R S L (visitTags side p inner ks) m n t ∧
      t ≤ 1+ks.length*(cost+69) ∧ Change b (p+3) H a (tags side x (m p) j i ks) m n := by
  induction ks generalizing m a with
  | nil => exact ⟨m, 1, .skip, by simp, Change.id hc⟩
  | cons q ks tail =>
    have exp : tags side x (m p) j i (q :: ks) =
        values side x (m p * component side (x i) q) j ++ tags side x (m p) j i ks := rfl
    rw [exp, List.length_append] at hs
    obtain ⟨x₁, t₁, hr₁, ht₁, hv₁, hw₁, hl₁, hh₁⟩ :=
      update_run (side := side) (I := I) (R := R) q bounds hp (by omega) hv hw
    have he₁ := he.move (by omega : b+4 < p+3) (by omega : H ≤ dat) hl₁ hh₁
    obtain ⟨x₂, t₂, hr₂, ht₂, h₂⟩ := ih x₁ a he₁ ((hl₁ _ (by omega)).trans hc) ha
      (by rw [hv₁]; omega) hw₁
    rw [hv₁] at h₂
    have h₂' := (h₂.shrink (show p+3 ≤ p+4 by omega)).before
      (m := m) (fun k hk _ => hl₁ k hk) hh₁
    have he₂ := h₂'.environment he (by omega) ha (by omega)
    have hv₂ : x₂ (p+3) = x i := (h₂'.low _ le_rfl (by omega)).trans hv
    have hp₂ : x₂ p = m p := h₂'.low _ (by omega) (by omega)
    obtain ⟨x₃, t₃, hr₃, ht₃, h₃⟩ := tail he₂ h₂'.cursor (by omega) hv₂
      (by rwa [hp₂]) (by rw [hp₂]; omega)
    rw [hp₂] at h₃
    refine ⟨x₃, _, .seq hr₁ (.seq hr₂ hr₃), ?_, ?_⟩
    · rw [List.length_cons, Nat.succ_mul]; omega
    · rw [exp]
      exact h₂'.append h₃ ha

theorem advance_run {l k : ℕ} (bounds : Region b H dat S L A x)
    (hb : b+4 < p) (hp : p+3 < H) (hd : H ≤ dat) (hl : l < d) (hk : k ≤ d)
    (he : Environment b dat x m) (hptr : m (p+2) = (↑(dat+l : ℕ)))
    (hcnt : m (p+1) = (↑(k+1 : ℕ))) :
    ∃ n, Run I R S L (advance b p) m n 33 ∧ n (p+2) = (↑(dat+(l+1) : ℕ)) ∧
      n (p+1) = (↑k : ℤ) ∧ (∀ i ≤ p, n i = m i) ∧ (∀ i ≥ H, n i = m i) := by
  have hS := bounds.space
  have hL := bounds.addresses
  let x₁ := set m (p+2) (↑(dat+(l+1) : ℕ))
  let inc := Instr.bin (p+2) .add (p+2) (b+2)
  have hv : Instr.value I m inc = (↑(dat+(l+1) : ℕ)) := by
    change m (p+2) + m (b+2) = _
    rw [hptr, he.one]
    omega
  have h₁ : Run I R S L (.atom inc) m x₁ 16 := by
    have hh : inc.step I m = x₁ := by rw [Instr.step, hv]; rfl
    rw [← hh]
    exact .atom ⟨by omega, by omega, by omega⟩ (by rw [hv, Int.natAbs_natCast]; omega)
  let x₂ := set x₁ (p+1) (↑k)
  let dec := Instr.bin (p+1) .sub (p+1) (b+2)
  have he' : Instr.value I x₁ dec = (↑k) := by
    change x₁ (p+1) - x₁ (b+2) = _
    rw [show x₁ (p+1) = _ from (set_ne _ _ (by omega : p+1 ≠ p+2)).trans hcnt,
      show x₁ (b+2) = _ from (set_ne _ _ (by omega : b+2 ≠ p+2)).trans he.one]
    omega
  have h₂ : Run I R S L (.atom dec) x₁ x₂ 16 := by
    have hh : dec.step I x₁ = x₂ := by rw [Instr.step, he']; rfl
    rw [← hh]
    exact .atom ⟨by omega, by omega, by omega⟩ (by rw [he', Int.natAbs_natCast]; omega)
  refine ⟨x₂, .seq h₁ h₂, (set_ne _ _ (by omega : p+2 ≠ p+1)).trans (set_same _ _ _),
    set_same _ _ _, ?_, ?_⟩
  · intro k hk
    exact (set_ne _ _ (by omega : k ≠ p+1)).trans (set_ne _ _ (by omega : k ≠ p+2))
  · intro k hk
    exact (set_ne _ _ (by omega : k ≠ p+1)).trans (set_ne _ _ (by omega : k ≠ p+2))

end Word3.Zero.Low.Emit
