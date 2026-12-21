import Word3.RankCall

/-! Linear memory operations used to deploy representative arrays, compact
IDs and packed labels. Scan state in registers 5 through 13 is preserved. -/

namespace Word3.Rank.Deploy
open Word3.Ram DotRam
variable {i a b c y n w s : ℕ} {m u v : Store}

def outside (m u : Store) (b n : ℕ) : Prop :=
  ∀ i, (5 ≤ i ∧ i < 14) ∨ 22 ≤ i → (i < b ∨ b+n ≤ i) → u i = m i

theorem outside.keep (h : outside m u b n) (hb : 22 ≤ b)
    (i : ℕ) (hi : 5 ≤ i) (hj : i < 14) : u i = m i :=
  h _ (Or.inl ⟨hi,hj⟩) (Or.inl (by omega))

theorem outside.middle (h : outside m u b n) (hi : 22 ≤ i)
    (hj : i < b ∨ b+n ≤ i) : u i = m i := h _ (Or.inr hi) hj

def blankBody : Code :=
  Raw.next (.store 0 2) <|
    Raw.next (.bin 0 .add 0 3) (.atom (.bin 1 .sub 1 3))

def blank : Code :=
  Raw.next (.const 2 0) <| Raw.next (.const 3 1) (.loop 1 blankBody)

theorem blank_loop (I : Store) (r : ℕ) (hs : s ≤ w) (hb : 22 ≤ b) (hn : b+n ≤ s)
    (m0 : m 0 = b) (m1 : m 1 = n) (m2 : m 2 = 0) (m3 : m 3 = 1) :
    ∃ out, Run I r s w (.loop 1 blankBody) m out (n*54+3) ∧
      (∀ i < n, out (b+i) = 0) ∧ outside m out b n := by
  induction n generalizing m b with
  | zero => exact ⟨m,.stop (by omega) (by simpa using m1),fun i hi => by omega,fun _ _ _ => rfl⟩
  | succ n ih =>
    let x := set m b 0
    let y := set x 0 (↑(b+1) : ℤ)
    let z := set y 1 n
    have r₁ : Run I r s w (.atom (.store 0 2)) m x 16 := by
      have rr := atom_value (I := I) (m := m) (r := r) (s := s) (w := w)
        (i := .store 0 2) (z := 0) (by simp [Instr.access,m0];omega) m2 (by simp)
      simpa only [Instr.dest,m0,Int.toNat_natCast] using rr
    have r₂ : Run I r s w (.atom (.bin 0 .add 0 3)) x y 16 :=
      atom_value (i := .bin 0 .add 0 3) (z := ↑(b+1)) (by simp [Instr.access];omega)
        (by simp [Instr.value,Op.eval,x,Ram.set,show 0≠b by omega,show 3≠b by omega,m0,m3])
        (by rw [Int.natAbs_natCast];omega)
    have r₃ : Run I r s w (.atom (.bin 1 .sub 1 3)) y z 16 :=
      atom_value (i := .bin 1 .sub 1 3) (z := ↑n) (by simp [Instr.access];omega)
        (by simp [Instr.value,Op.eval,y,x,Ram.set,show 1≠b by omega,show 3≠b by omega,m1,m3])
        (by rw [Int.natAbs_natCast];omega)
    have held (i) (hi : 2 ≤ i) : z i = x i :=
      (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))
    have rr : Run I r s w blankBody m z 50 := .seq r₁ (.seq r₂ r₃)
    obtain ⟨out,run,values,frame⟩ := ih (m := z) (b := b+1) (by omega) (by omega)
      ((set_ne _ _ (by decide)).trans (set_same _ _ _)) (set_same _ _ _)
      ((held _ (by decide)).trans ((set_ne _ _ (by omega)).trans m2))
      ((held _ (by decide)).trans ((set_ne _ _ (by omega)).trans m3))
    rw [show n.succ*54+3 = 50+(n*54+3)+4 by omega]
    refine ⟨_,.next (by omega) (by rw [m1];omega) rr run,?_,?_⟩
    · intro i hi
      cases i with
      | zero => exact (frame b (by omega) (by omega)).trans ((held b (by omega)).trans (set_same _ _ _))
      | succ i => rw [show b+i.succ = b+1+i by omega];exact values i (by omega)
    intro i hi h
    exact (frame _ hi (by omega)).trans ((held _ (by omega)).trans (set_ne _ _ (by omega)))

theorem blank_run (I : Store) (r : ℕ) (hs : s ≤ w) (hb : 22 ≤ b) (hn : b+n ≤ s)
    (m0 : m 0 = b) (m1 : m 1 = n) :
    ∃ out, Run I r s w blank m out (n*54+37) ∧
      (∀ i < n, out (b+i) = 0) ∧ outside m out b n := by
  let u := set m 2 0
  let v := set u 3 1
  have r₁ : Run I r s w (.atom (.const 2 0)) m u 16 :=
    atom_value (i := .const 2 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have r₂ : Run I r s w (.atom (.const 3 1)) u v 16 :=
    atom_value (i := .const 3 1) (z := 1) (by simp [Instr.access];omega) rfl (by simp;omega)
  obtain ⟨out,run,hv,hf⟩ := blank_loop (m := v) I r hs hb hn
    (by simp [v,u,Ram.set,m0]) (by simp [v,u,Ram.set,m1]) (by simp [v,u,Ram.set]) (set_same _ _ _)
  have all := Run.seq r₁ (Run.seq r₂ run)
  rw [show n*54+37 = 16+(16+(n*54+3)+1)+1 by omega]
  exact ⟨out,all,hv,fun i hi he => (hf _ hi he).trans
    ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))⟩

end Word3.Rank.Deploy
