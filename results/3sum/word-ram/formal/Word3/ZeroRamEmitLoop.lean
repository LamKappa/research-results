import Word3.ZeroRamEmitTags

namespace Word3.Zero.Low.Emit

open Word3.Ram Factor

variable {d j b p H dat S L A a R cost : ℕ} {m : Store} {x : Digits d}
    {I : Store} {side : Side} {inner : Code}

def consecutive (l : ℕ) (is : List (Fin d)) :=
  ∀ k (hk : k < is.length), is[k].val = l+k

theorem successive (d : ℕ) : consecutive 0 (List.finRange d) := by
  intro k hk
  simp [List.getElem_finRange]

theorem rows_run {l : ℕ} (is : List (Fin d)) (bounds : Region b H dat S L A x)
    (hb : b+4 < p) (hp : p+4*(j+1)+2 ≤ H)
    (ih : Standard side b (p+4) H dat S L A x I R j inner cost)
    (he : Environment b dat x m) (hc : m (b+4) = (a : ℤ)) (ha : H ≤ a)
    (hw : (m p).natAbs * atomBound A ^ (j+1) ≤ L)
    (hs : a+2*(rows side x (m p) j is).length ≤ dat)
    (hord : consecutive l is) (hlen : l + is.length ≤ d)
    (hcount : m (p+1) = (↑is.length : ℤ)) (hptr : m (p+2) = (↑(dat+l : ℕ))) :
    ∃ n t, Run I R S L (.loop (p+1) (body side b p inner)) m n t ∧
      t ≤ 3+is.length*(470+6*cost) ∧ Change b p H a (rows side x (m p) j is) m n := by
  have hS := bounds.space
  have hL := bounds.addresses
  induction is generalizing l m a with
  | nil => exact ⟨m, 3, .stop (by omega) hcount, by simp, Change.id hc⟩
  | cons i is tail =>
    have exp : rows side x (m p) j (i :: is) =
        tags side x (m p) j i (List.finRange 6) ++ rows side x (m p) j is := rfl
    rw [exp, List.length_append] at hs
    have hcur : i.val = l := hord 0 (by simp)
    have hnext : consecutive (l+1) is := by
      intro k hk
      have h := hord (k+1) (by simpa using hk)
      simp only [List.getElem_cons_succ] at h
      omega
    rw [List.length_cons] at hlen hcount
    let load := Instr.load (p+3) (p+2)
    let x₀ := set m (p+3) (x i)
    have hval : Instr.value I m load = x i := by
      change m (m (p+2)).toNat = _
      rw [hptr, Int.toNat_natCast, ← hcur]
      exact he.digits i
    have h₀ : Run I R S L (.atom load) m x₀ 16 := by
      have h : load.step I m = x₀ := by rw [Instr.step, hval]; rfl
      rw [← h]
      apply Run.atom
      · change p+3 < S ∧ p+2 < S ∧ 0 ≤ m (p+2) ∧ (m (p+2)).toNat < S
        rw [hptr, Int.toNat_natCast]
        omega
      · have hcoeff := bounds.coeff
        have hxi := bounds.digits i
        unfold atomBound at hcoeff
        rw [hval]
        omega
    have hl₀ : ∀ k ≤ p+2, x₀ k = m k := fun k hk => set_ne _ _ (by omega)
    have hh₀ : ∀ k ≥ H, x₀ k = m k := fun k hk => set_ne _ _ (by omega)
    have he₀ := he.move (by omega : b+4 < p+2) (by omega : H ≤ dat) hl₀ hh₀
    have hv₀ := hl₀ p (by omega)
    obtain ⟨x₁, t₁, hr₁, ht₁, h₁⟩ := tags_run (i := i) (List.finRange 6) bounds hb hp ih
      he₀ ((hl₀ _ (by omega)).trans hc) ha (set_same _ _ _) (by rwa [hv₀]) (by rw [hv₀]; omega)
    rw [hv₀] at h₁
    rw [List.length_finRange] at ht₁
    have h₁' := (h₁.shrink (show p+2 ≤ p+3 by omega)).before
      (m := m) (fun k hk _ => hl₀ k hk) hh₀
    have he₁ := h₁'.environment he (by omega) ha (by omega)
    obtain ⟨x₂, hr₂, hp₂, hc₂, hl₂, hh₂⟩ := advance_run (I := I) (R := R)
      (l := l) (k := is.length) (p := p) bounds hb (by omega) (by omega)
      (by omega) (by omega) he₁ ((h₁'.low _ (by omega) (by omega)).trans hptr)
      ((h₁'.low _ (by omega) (by omega)).trans hcount)
    have he₂ := he₁.move hb (by omega : H ≤ dat) hl₂ hh₂
    have hv₂ : x₂ p = m p := (hl₂ _ le_rfl).trans (h₁'.low _ (by omega) (by omega))
    obtain ⟨x₃, t₃, hr₃, ht₃, h₃⟩ := tail he₂ ((hl₂ _ (by omega)).trans h₁'.cursor)
      (by omega) (by rwa [hv₂]) (by rw [hv₂]; omega) hnext (by omega) hc₂ hp₂
    rw [hv₂] at h₃
    have h₃' := h₃.before (m := x₁) (fun k h _ => hl₂ k h) hh₂
    have hmore : m (p+1) ≠ 0 := by omega
    refine ⟨x₃, _, .next (by omega) hmore (.seq h₀ (.seq hr₁ hr₂)) hr₃, ?_, ?_⟩
    · rw [List.length_cons, Nat.succ_mul]
      omega
    · rw [exp]
      exact (h₁'.shrink (by omega)).append h₃' ha

def steps (d : ℕ) : ℕ → ℕ
  | 0 => 33
  | j+1 => 37 + d*(470+6*steps d j)

theorem steps_bound (d j : ℕ) : steps d j ≤ (33+80*j)*(6*d+1)^j := by
  induction j with
  | zero => simp [steps]
  | succ j ih =>
    have h := Nat.mul_le_mul_right (6*d+1) ih
    have hm : 6*d+1 ≤ (6*d+1)^(j+1) := by
      simpa using Nat.pow_le_pow_right (n := 6*d+1) (by omega) (show 1 ≤ j+1 by omega)
    have ha : 37+470*d ≤ 80*(6*d+1)^(j+1) := by omega
    have hf : d*(6*steps d j) ≤ (33+80*j)*(6*d+1)^(j+1) := by
      rw [pow_succ, ← Nat.mul_assoc (33+80*j)]
      exact le_trans (by rw [show d*(6*steps d j) = steps d j * (6*d) by ring]
                         exact Nat.mul_le_mul_left _ (Nat.le_succ _)) h
    rw [steps, Nat.mul_add, show 33+80*(j+1) = 80+(33+80*j) by omega,
      Nat.add_mul 80 (33+80*j), Nat.mul_comm d 470]
    omega

theorem produce_run (side : Side) (bounds : Region b H dat S L A x)
    (hb : b+4 < p) (hp : p+4*j+2 ≤ H) :
    Standard side b p H dat S L A x I R j (produce side b p j) (steps d j) := by
  induction j generalizing p with
  | zero => exact emit_run bounds hb hp
  | succ j ih =>
    intro m a he hc ha hlen hbound
    have hS := bounds.space
    have hL := bounds.addresses
    have hd : H ≤ dat := by omega
    have hi := ih (p := p+4) (by omega) (by omega)
    let x₁ := set m (p+1) (m b)
    let x₂ := set x₁ (p+2) (x₁ (b+1))
    have hr₁ : Run I R S L (.atom (.copy (p+1) b)) m x₁ 16 := by
      exact .atom ⟨by omega, by omega⟩ (by
        change (m b).natAbs ≤ L
        rw [he.dim, Int.natAbs_natCast]; omega)
    have hx₁ : x₁ (b+1) = (dat : ℤ) := (set_ne _ _ (by omega : b+1 ≠ p+1)).trans he.src
    have hr₂ : Run I R S L (.atom (.copy (p+2) (b+1))) x₁ x₂ 16 := by
      exact .atom ⟨by omega, by omega⟩ (by
        change (x₁ (b+1)).natAbs ≤ L
        rw [hx₁, Int.natAbs_natCast]; omega)
    have hl : ∀ i ≤ p, x₂ i = m i := by
      intro i h
      exact (set_ne _ _ (by omega : i ≠ p+2)).trans (set_ne _ _ (by omega : i ≠ p+1))
    have hh : ∀ i ≥ H, x₂ i = m i := by
      intro i h
      exact (set_ne _ _ (by omega : i ≠ p+2)).trans (set_ne _ _ (by omega : i ≠ p+1))
    have he₂ := he.move hb hd hl hh
    have hc₂ : x₂ (p+1) = (↑(List.finRange d).length : ℤ) := by
      rw [List.length_finRange]
      exact (set_ne _ _ (by omega : p+1 ≠ p+2)).trans ((set_same _ _ _).trans he.dim)
    have hp₂ : x₂ (p+2) = (dat : ℤ) := (set_same _ _ _).trans hx₁
    have hval := hl p le_rfl
    rw [values_succ] at hlen ⊢
    obtain ⟨x₃, t₃, hr₃, ht₃, h₃⟩ := rows_run (List.finRange d) bounds hb hp hi
      he₂ ((hl _ (by omega)).trans hc) ha (by rwa [hval]) (by rwa [hval])
      (successive d) (by simp) hc₂ hp₂
    rw [List.length_finRange] at ht₃
    rw [hval] at h₃
    exact ⟨x₃, _, .seq hr₁ (.seq hr₂ hr₃), by rw [steps]; omega,
      h₃.before (fun i hi _ => hl i hi) hh⟩

end Word3.Zero.Low.Emit
