import Word3.Term

namespace Word3.Ram.Term
variable {D : Device} {m n : Store} {l h i j p : Nat} {e : Term}

def Done (D : Device) (e : Term) (m : Store) (p : Nat) (n : Store) :=
  n p = e.val D.input m ∧ Keep m n p (p+e.height)

theorem execute (r : Ready D m l h e) (lp : l ≤ p) (ph : p+e.height ≤ h) (hw : h ≤ D.words) :
    Achieves D (e.code p) m e.charge (Done D e m p) := by
  have hpos := e.height_pos
  have pOk : p < D.words := by omega
  induction e generalizing m p with
  | constant z =>
    apply Achieves.atom (ha := (show Instr.access D.words D.length m (.const p z) from pOk))
    · exact r
    · exact ⟨set_same .., Keep.store (i := p) m z (Nat.le_refl _) (by omega)⟩
  | reg i =>
    have ha : Instr.access D.words D.length m (.copy p i) := ⟨pOk, r.1⟩
    exact Achieves.atom ha r.2.2 ⟨set_same .., Keep.store (i := p) m _ (Nat.le_refl _) (by omega)⟩
  | mem a ih =>
    obtain ⟨ra,idx,out,bnd⟩ := r
    have u := ih ra lp ph hpos pOk
    have hh := a.height_pos
    unfold code charge
    apply Achieves.seq u
    intro n hn
    obtain ⟨eq,fr⟩ := hn
    have f := fr.expand lp ph
    have vv : n (n p).toNat = m (a.val D.input m).toNat := by rw [eq]; exact f _ out
    have ha : Instr.access D.words D.length n (.load p p) := by
      exact ⟨pOk,pOk,(by rw [eq]; exact idx)⟩
    apply Achieves.atom ha
    · change (n (n p).toNat).natAbs ≤ D.limit
      rw [vv]; exact bnd
    · exact ⟨(set_same ..).trans vv, fr.trans (Keep.store (i := p) _ _ (Nat.le_refl _) (by omega))⟩
  | port a ih =>
    obtain ⟨ra,idx,bnd⟩ := r
    have u := ih ra lp ph hpos pOk
    have hh := a.height_pos
    unfold code charge
    apply Achieves.seq u
    intro n hn
    obtain ⟨eq,fr⟩ := hn
    have ha : Instr.access D.words D.length n (.input p p) :=
      ⟨pOk,pOk,(by rw [eq]; exact idx)⟩
    apply Achieves.atom ha
    · change (D.input (n p).toNat).natAbs ≤ D.limit
      rw [eq]; exact bnd
    · refine ⟨?_,fr.trans (Keep.store (i := p) _ _ (Nat.le_refl _) (by omega))⟩
      exact (set_same ..).trans (congrArg (fun u : Int => D.input u.toNat) eq)
  | op f a b ia ib =>
    obtain ⟨ra,rb,rc⟩ := r
    rw [height] at ph
    have hb := height_pos b
    have ha := height_pos a
    have aa := ia ra lp (by omega) ha pOk
    rw [code,charge,show a.charge + b.charge + 18 = a.charge + (b.charge+16+1) + 1 by omega]
    apply Achieves.seq aa
    intro n hn
    obtain ⟨ea,fa⟩ := hn
    obtain ⟨rb',hb'⟩ := rb.transfer (fa.expand lp (by omega))
    have bb := ib rb' (Nat.le.step lp) (by omega) hb (by omega)
    apply Achieves.seq bb
    intro x hx
    obtain ⟨eb,fb⟩ := hx
    have e : f.eval (x p) (x (p+1)) = f.eval (a.val D.input m) (b.val D.input m) := by
      rw [eb,hb',fb p (.inl (by omega)),ea]
    have ok : Instr.access D.words D.length x (.bin p f p (p+1)) := ⟨pOk,pOk,by omega⟩
    apply Achieves.atom ok
    · change (f.eval (x p) (x (p+1))).natAbs ≤ D.limit
      rw [e]; exact rc
    · refine ⟨(set_same ..).trans e,?_⟩
      rw [height]
      exact (fa.expand (Nat.le_refl _) (by omega)).trans
        ((fb.expand (by omega) (by omega)).trans (Keep.store (i := p) _ _ (Nat.le_refl _) (by omega)))
  | choose c a b ic ia ib =>
    obtain ⟨r₀,hsel⟩ := r
    have hc := c.height_pos
    have ha := a.height_pos
    have hb := b.height_pos
    rw [height] at ph
    have run := ic r₀ lp (by omega) hc pOk
    rw [code,charge,show c.charge + max a.charge b.charge + 4 =
      c.charge + (max a.charge b.charge+3) + 1 by omega]
    apply Achieves.seq run
    intro n hn
    obtain ⟨eq,fr⟩ := hn
    apply Achieves.branch pOk
    · intro he
      have hz := eq.symm.trans he
      rw [ite_eq_left hz] at hsel
      obtain ⟨r',v⟩ := hsel.transfer (fr.expand lp (by omega))
      apply ((ia r' lp (by omega) ha pOk).le (Nat.le_max_left _ _)).imp
      rintro x ⟨ex,fx⟩
      unfold Done
      rw [val,ite_eq_left hz,height]
      exact ⟨ex.trans v,(fr.expand (Nat.le_refl _) (by omega)).trans
        (fx.expand (Nat.le_refl _) (by omega))⟩
    · intro he
      have hz : c.val D.input m ≠ 0 := by rwa [← eq]
      rw [ite_eq_right hz] at hsel
      obtain ⟨r',v⟩ := hsel.transfer (fr.expand lp (by omega))
      apply ((ib r' lp (by omega) hb pOk).le (Nat.le_max_right _ _)).imp
      rintro x ⟨ex,fx⟩
      unfold Done
      rw [val,ite_eq_right hz,height]
      exact ⟨ex.trans v,(fr.expand (Nat.le_refl _) (by omega)).trans
        (fx.expand (Nat.le_refl _) (by omega))⟩

end Word3.Ram.Term
