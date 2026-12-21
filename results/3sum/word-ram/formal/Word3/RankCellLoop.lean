import Word3.RankCellStatic

namespace Word3.Rank.CellRam
open Word3.Ram DotRam Packed Terms
variable {p k s w H b c : ℕ} [Fact p.Prime] {m u : Store}

structure Record (p k : ℕ) where
  target : Target p k
  counts : PairType p k → ℕ

def valid (H : ℕ) (l : List (Record p k)) := ∀ r ∈ l, ∀ t, r.counts t ≤ H

def holds (m : Store) (b : ℕ) (l : List (Record p k)) : Prop :=
  ∀ i : Fin l.length, m (b+i.val*stride p k) = ↑(pack (l.get i).target) ∧
    ∀ t, m (b+i.val*stride p k+off t) = ↑((l.get i).counts t)

def result (l : List (Record p k)) :=
  (l.map fun r => fromHistogram r.counts (pay r.target)).sum

def sweep (p k : ℕ) [Fact p.Prime] : Code :=
  .loop 37 (.seq (dispatch (allWords p (k+k) : List (Target p k)))
    (.seq (.atom (.bin 40 .add 40 38)) (.atom (.bin 37 .sub 37 39))))

def rate (p k : ℕ) := price p k (choices p k)+38

theorem stride_pos (p k : ℕ) : 0 < stride p k := by unfold stride;omega

omit [Fact p.Prime] in
theorem tail {z : Record p k} {l : List (Record p k)}
    (h : holds m b (z::l)) (hf : keep 37 m u) (hb : 45 ≤ b) :
    holds u (b+stride p k) l := by
  intro i
  have hprev := h i.succ
  have haddr : b+i.succ.val*stride p k = b+stride p k+i.val*stride p k := by
    rw [Fin.val_succ,Nat.succ_mul]
    omega
  rw [haddr] at hprev
  exact ⟨(hf _ (Or.inr (by omega))).trans hprev.1,fun t =>
    (hf _ (Or.inr (by omega))).trans (hprev.2 t)⟩

theorem sweep_run (I : Store) (r : ℕ) (hs : s ≤ w)
    (l : List (Record p k)) (h : holds m b l) (hval : valid H l)
    (hb : 45 ≤ b) (hmem : b+l.length*stride p k ≤ s)
    (h37 : m 37 = l.length) (h38 : m 38 = stride p k) (h39 : m 39 = 1)
    (h40 : m 40 = b) (h41 : m 41 = c)
    (hsize : choices p k ≤ w) (hH : 1 ≤ H) (hv : H ≤ w)
    (hpow : H^k ≤ w) (hw : c+l.length*budget p k H ≤ w)
    (lpos : l.length ≤ w) :
    ∃ out time, Run I r s w (sweep p k) m out time ∧ time ≤ l.length*rate p k+3 ∧
      keep 37 m out ∧ out 41 = ↑(c+result l) := by
  induction l generalizing b c m with
  | nil =>
    exact ⟨m,3,.stop (by omega) (by simpa using h37),by simp,fun _ _ => rfl,by simpa [result]⟩
  | cons z l ih =>
    rw [List.length_cons,Nat.succ_mul] at hmem hw
    rw [List.length_cons] at lpos
    have hstride := stride_pos p k
    have hc := hval z List.mem_cons_self
    have he : m b = ↑(pack z.target) ∧ ∀ t, m (b+off t) = ↑(z.counts t) := by
      simpa using h ⟨0,by simp⟩
    have head : Terms.Input m s b H off z.counts :=
      ⟨h40,by omega,hc,fun t => by have := off_bound t;omega,he.2⟩
    obtain ⟨v,t,run,ht,pr,score⟩ := dispatch_run I r hs z.target z.counts head hb
      (by omega) he.1 h41 hsize hH hv hpow (by omega) (allWords p (k+k)) (mem_allWords _)
    rw [allWords_length] at ht
    let y := set v 40 (↑(b+stride p k) : ℤ)
    let u := set y 37 l.length
    have r₁ : Run I r s w (.atom (.bin 40 .add 40 38)) v y 16 :=
      atom_value (i := .bin 40 .add 40 38) (z := ↑(b+stride p k))
        (by simp [Instr.access];omega)
        (by rw [Instr.value,pr 40 (by decide),pr 38 (by decide),h40,h38,Op.eval];omega)
        (by rw [Int.natAbs_natCast];omega)
    have r₂ : Run I r s w (.atom (.bin 37 .sub 37 39)) y u 16 :=
      atom_value (i := .bin 37 .sub 37 39) (z := ↑l.length)
        (by simp [Instr.access];omega)
        (by simp [Instr.value,Op.eval,y,Ram.set,pr 37 (by decide),pr 39 (by decide),h37,h39])
        (by rw [Int.natAbs_natCast];omega)
    have fixed (i) (hi : i < 40) (hne : i ≠ 37) : u i = m i :=
      (set_ne _ _ hne).trans ((set_ne _ _ (by omega)).trans (pr _ (by omega)))
    have stable : keep 37 m u := fun i hi =>
      (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans (pr _ (by omega)))
    have hist := histogram_le z.target z.counts hc
    have hacc : u 41 = ↑(c+fromHistogram z.counts (pay z.target)) :=
      (set_ne _ _ (by decide)).trans ((set_ne _ _ (by decide)).trans score)
    obtain ⟨out,a,rr,ha,rest,hout⟩ := ih (tail h stable hb)
      (fun x hx => hval x (List.mem_cons_of_mem _ hx)) (by omega) (by omega) (set_same _ _ _)
      ((fixed _ (by decide) (by decide)).trans h38) ((fixed _ (by decide) (by decide)).trans h39)
      ((set_ne _ _ (by decide)).trans (set_same _ _ _)) hacc (by omega) (by omega)
    have step := Run.seq run (Run.seq r₁ r₂)
    have all := Run.next (i := 37) (by omega : 37 < s)
      (by rw [h37,List.length_cons];omega : m 37 ≠ 0) step rr
    refine ⟨_,_,all,?_,stable.chain rest,by simpa [result,Nat.add_assoc] using hout⟩
    rw [List.length_cons,Nat.succ_mul]
    change t ≤ price p k (choices p k) at ht
    unfold rate at *
    omega

end Word3.Rank.CellRam
