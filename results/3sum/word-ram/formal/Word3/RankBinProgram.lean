import Word3.RankBinSweep

/-! Entire one-side B statistic from old or newly compressed identifiers. -/

namespace Word3.Rank.BinData
open Word3.Ram DotRam Finset Partition

def setCount : ℕ → Code
  | 0 => .atom (.const 47 1)
  | k+1 => .seq (setCount k) (.atom (.bin 47 .mul 47 45))

def runCode (p k : ℕ) [Fact p.Prime] : Code :=
  Raw.next (.const 46 0) (.seq (setCount k) (scan p k))

def totalTicks (p k d N : ℕ) :=
  d^k*(k*85+94+cost p k N)+17*k+37

variable {A T : Type} {p d s w k c t z : ℕ} {m : Store}

theorem setCount_run (I : Store) (r : ℕ) (hs : 48 ≤ s) (hd : 0 < d) (hw : d^k ≤ w)
    (h : m 45 = d) :
    ∃ out, Run I r s w (setCount k) m out (k*17+16) ∧ out 47 = ↑(d^k) ∧
      ∀ i, i ≠ 47 → out i = m i := by
  induction k with
  | zero =>
    have run : Run I r s w (.atom (.const 47 1)) m (set m 47 1) 16 :=
      atom_value (i := .const 47 1) (z := 1) (by simp [Instr.access];omega) rfl (by simpa using hw)
    exact ⟨_,run,by simp,fun _ hi => set_ne _ _ hi⟩
  | succ k ih =>
    obtain ⟨v,run,hv,keep⟩ := ih ((Nat.pow_le_pow_right hd (Nat.le_succ _)).trans hw)
    have rr : Run I r s w (.atom (.bin 47 .mul 47 45)) v (set v 47 (↑(d^(k+1)) : ℤ)) 16 :=
      atom_value (i := .bin 47 .mul 47 45) (z := ↑(d^(k+1))) (by simp [Instr.access];omega)
        (by rw [Instr.value,hv,keep 45 (by decide),h,Op.eval,pow_succ,Int.natCast_mul])
        (by rw [Int.natAbs_natCast];omega)
    rw [show k.succ*17+16 = k*17+16+16+1 by omega]
    have all := Run.seq run rr
    exact ⟨_,all,set_same _ _ _,fun i hi => (set_ne _ _ hi).trans (keep _ hi)⟩

namespace Layout
variable [Fact p.Prime] [DecidableEq A] {L : Layout A p d}

theorem scan_run (I : Store) (r : ℕ) (h : L.Ready m) (fit : L.Fits k s w)
    (h₄₁ : m 41 = c) (h₄₆ : m 46 = t) (h₄₇ : m 47 = z) (ht : t+z ≤ w)
    (hlim : c + z*limit p k L.count ≤ w) :
    ∃ out time, Run I r s w (scan p k) m out time ∧
      time ≤ z*(k*85+94+cost p k L.count)+3 ∧
      out 41 = ↑(c+∑ i ∈ range z, L.each fit.dim k (t+i)) ∧ L.Steady k m out := by
  have hs := fit.right
  have hl := fit.start
  induction z generalizing m t c with
  | zero =>
    refine ⟨m,3,.stop (by omega) (by simpa using h₄₇),by simp,?_,fun _ _ => rfl⟩
    simpa using h₄₁
  | succ z ih =>
    rw [Nat.succ_mul] at hlim
    obtain ⟨v,u,rr,hu,he,hf⟩ := attempt_run I r h fit h₄₁ h₄₆ (by omega) (by omega)
    have hpre : L.Steady k m v := fun j hj => hf j (Or.inl hj)
    have hv := h.move fit hpre
    obtain ⟨m',ra,ht',hz',hc',hstable⟩ := advance_run I r hv fit
      ((hf 46 (Or.inr (Or.inl rfl))).trans h₄₆) ((hf 47 (Or.inr (Or.inr rfl))).trans h₄₇) ht
    have hbound := L.each_le fit.dim k t
    obtain ⟨out,b,run,hb,hout,hr⟩ := ih (hv.move fit hstable) (hc'.trans he) ht' hz'
      (by omega) (by omega)
    have step := Run.seq rr ra
    have rtotal := Run.next (i := 47) (by omega : 47 < s) (by rw [h₄₇];omega : m 47 ≠ 0)
      step run
    refine ⟨_,_,rtotal,?_,?_,fun i hi =>
      (hr _ hi).trans ((hstable _ hi).trans (hpre _ hi))⟩
    · rw [Nat.succ_mul]
      omega
    rw [sum_range_succ',hout]
    have heq : (∑ i ∈ range z, L.each fit.dim k (t+(i+1))) =
        ∑ i ∈ range z, L.each fit.dim k (t+1+i) := sum_congr rfl fun i _ =>
      congrArg (L.each fit.dim k) (by omega)
    rw [heq]
    congr 1
    change c + L.each fit.dim k t + _ = c + (_ + L.each fit.dim k t)
    ac_rfl

theorem run [DecidableEq T] (I : Store) (r : ℕ) (h : L.Ready m) (fit : L.Fits k s w)
    (h₄₁ : m 41 = c) (hk : 0 < k) (ht : d^k ≤ w)
    (hlim : c + d^k*limit p k L.count ≤ w)
    {tag : A → T} (codes : Codes L.side.items.toFinset tag L.side.key L.count) :
    ∃ out time, Run I r s w (runCode p k) m out time ∧
      time ≤ totalTicks p k d L.count ∧
      out 41 = ↑(c+bScore L.side.items.toFinset L.x tag k) ∧ L.Steady k m out := by
  have hs := fit.right
  have hl := fit.start
  let v := set m 46 0
  have r₁ : Run I r s w (.atom (.const 46 0)) m v 16 :=
    atom_value (i := .const 46 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  obtain ⟨u,r₂,count,keep⟩ := setCount_run (m := v) I r (by omega : 48 ≤ s) fit.dim ht
    ((set_ne _ _ (by decide)).trans h.dim)
  have stable : L.Steady k m u := by
    intro i hi
    unfold Safe at hi
    exact (keep _ (by omega)).trans (set_ne _ _ (by omega))
  obtain ⟨out,t,rr,ht',he,hout⟩ := scan_run (c := c) (t := 0) I r (h.move fit stable) fit
    ((keep _ (by decide)).trans ((set_ne _ _ (by decide)).trans h₄₁))
    ((keep _ (by decide)).trans (set_same _ _ _)) count (by simpa using ht) hlim
  refine ⟨_,_,.seq r₁ (.seq r₂ rr),?_,?_,fun i hi => (hout _ hi).trans (stable _ hi)⟩
  · unfold totalTicks
    omega
  · rw [bounded_grouping hk codes]
    simpa only [Nat.zero_add,each,sum_ordinals,term] using he

end Layout
end Word3.Rank.BinData
