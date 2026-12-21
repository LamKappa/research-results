import Word3.RankScanRam

namespace Word3.Rank.ScanRam
open Word3.Ram
variable {M : Type} {I m u : Store} {r s w j : ℕ} {C : Context M} {E : Stages}

structure Done (C : Context M) (j : ℕ) (m : Store) : Prop where
  stop : m 5 = 0
  index : m 6 = j
  a : m 11 = ↑(C.checks.first.value (C.row j))
  b : m 12 = ↑(C.checks.second.value (C.row j))
  c : m 13 = ↑(C.checks.third.value (C.row j))
  data : C.data m

def Good (C : Context M) (j : ℕ) :=
  Test.Accepted C.checks.first C.checks.second C.checks.third (C.row j)

def Outcome (C : Context M) (j : ℕ) (m : Store) :=
  (Good C j → Done C j m) ∧ (¬Good C j → Header C (j+1) m)

def thirdCost (E : Stages) (j : ℕ) := E.c.price j + 123 + 33

def secondCost (C : Context M) (E : Stages) (j : ℕ) :=
  E.b.price j + 123 + if C.checks.second.Pass (C.row j) then thirdCost E j else 33

def cost (C : Context M) (E : Stages) (j : ℕ) :=
  E.a.price j + 123 + if C.checks.first.Pass (C.row j) then secondCost C E j else 33

theorem advance_run (I : Store) (r : ℕ) (h : Space C s w)
    (hj : j < C.count) (hm : Header C j m) (hfail : ¬Good C j) :
    ∃ u, Run I r s w advance m u 33 ∧ Outcome C j u := by
  let v := set m 6 (↑(j+1) : ℤ)
  let u := set v 5 (↑(C.count-(j+1)) : ℤ)
  have hs := h.registers
  have hw := h.indices
  have r₁ : Run I r s w (.atom (.bin 6 .add 6 7)) m v 16 :=
    DotRam.atom_value (i := .bin 6 .add 6 7) (z := ↑(j+1))
      (by simp [Instr.access];omega) (by rw [Instr.value,hm.curr,hm.one,Op.eval];omega)
      (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 5 .sub 5 7)) v u 16 :=
    DotRam.atom_value (i := .bin 5 .sub 5 7) (z := ↑(C.count-(j+1)))
      (by simp [Instr.access];omega) (by simp [Instr.value,Op.eval,v,Ram.set,hm.left,hm.one];omega)
      (by rw [Int.natAbs_natCast];omega)
  have hhigh (i) (hi : 7 ≤ i) : u i = m i :=
    (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))
  refine ⟨u,?_,fun h => (hfail h).elim,fun _ => ?_⟩
  · exact .seq r₁ r₂
  exact ⟨set_same _ _ _,(set_ne _ _ (by decide)).trans (set_same _ _ _),
    (hhigh _ (by decide)).trans hm.one,(hhigh _ (by decide)).trans hm.a,
    (hhigh _ (by decide)).trans hm.b,(hhigh _ (by decide)).trans hm.c,
    C.frame hm.data (fun i hi => hhigh i (by omega))⟩

theorem accept_run (I : Store) (r : ℕ) (h : Space C s w) (hm : Header C j m)
    (hgood : Good C j)
    (h₁ : m 11 = ↑(C.checks.first.value (C.row j)))
    (h₂ : m 12 = ↑(C.checks.second.value (C.row j)))
    (h₃ : m 13 = ↑(C.checks.third.value (C.row j))) :
    ∃ u, Run I r s w accept m u 16 ∧ Outcome C j u := by
  have hs := h.registers
  refine ⟨set m 5 0, DotRam.atom_value (i := .const 5 0) (z := 0)
    (by simp [Instr.access];omega) rfl (by simp),fun _ => ?_,fun hn => (hn hgood).elim⟩
  exact ⟨set_same _ _ _,(set_ne _ _ (by decide)).trans hm.curr,
    (set_ne _ _ (by decide)).trans h₁,(set_ne _ _ (by decide)).trans h₂,
    (set_ne _ _ (by decide)).trans h₃,C.frame hm.data (fun i hi => set_ne _ _ (by omega))⟩

theorem third_run (ev : Evaluations C I r s w E) (h : Space C s w)
    (hj : j < C.count) (hm : Header C j m) (ok : C.checks.Reached (C.row j))
    (h₁ : m 11 = ↑(C.checks.first.value (C.row j)))
    (h₂ : m 12 = ↑(C.checks.second.value (C.row j))) :
    ∃ u t, Run I r s w (third C.checks E) m u t ∧ t ≤ thirdCost E j ∧ Outcome C j u := by
  obtain ⟨v,t,run,ht,reg,flag,h₃,hprev⟩ := call_run (new := 13) (old := 10)
    ev.c h.c h hj ok hm (by decide) (by decide) (by decide) (by decide) hm.c
  have hs := h.registers
  unfold thirdCost
  by_cases hv : v 4 = 0
  · obtain ⟨u,rr,hr⟩ := accept_run I r h reg ⟨ok.1,ok.2,flag.mp hv⟩
      ((hprev _ (by decide) (by decide)).trans h₁) ((hprev _ (by decide) (by decide)).trans h₂) h₃
    have branch : Run I r s w (.test 4 accept advance) v u 19 :=
      .test (by omega) (by rw [ite_eq_left hv];exact rr)
    exact ⟨_,_,.seq run branch,by omega,hr⟩
  · obtain ⟨u,rr,hr⟩ := advance_run I r h hj reg (fun g => hv (flag.mpr g.2.2))
    have branch : Run I r s w (.test 4 accept advance) v u 36 :=
      .test (by omega) (by rw [ite_eq_right hv];exact rr)
    exact ⟨_,_,.seq run branch,by omega,hr⟩


theorem second_run (ev : Evaluations C I r s w E) (h : Space C s w)
    (hj : j < C.count) (hm : Header C j m) (ok : C.checks.first.Pass (C.row j))
    (h₁ : m 11 = ↑(C.checks.first.value (C.row j))) :
    ∃ u t, Run I r s w (second C.checks E) m u t ∧ t ≤ secondCost C E j ∧ Outcome C j u := by
  obtain ⟨v,t,run,ht,reg,flag,h₂,hprev⟩ := call_run (new := 12) (old := 9)
    ev.b h.b h hj ok hm (by decide) (by decide) (by decide) (by decide) hm.b
  have hs := h.registers
  unfold secondCost
  by_cases hv : v 4 = 0
  · obtain ⟨u,b,rr,hb,hr⟩ := third_run ev h hj reg ⟨ok,flag.mp hv⟩
      ((hprev _ (by decide) (by decide)).trans h₁) h₂
    have branch : Run I r s w (.test 4 (third C.checks E) advance) v u (b+3) :=
      .test (by omega) (by rw [ite_eq_left hv];exact rr)
    rw [ite_eq_left (flag.mp hv)]
    exact ⟨_,_,.seq run branch,by omega,hr⟩
  · obtain ⟨u,rr,hr⟩ := advance_run I r h hj reg (fun g => hv (flag.mpr g.2.1))
    have branch : Run I r s w (.test 4 (third C.checks E) advance) v u 36 :=
      .test (by omega) (by rw [ite_eq_right hv];exact rr)
    rw [ite_eq_right (mt flag.mpr hv)]
    exact ⟨_,_,.seq run branch,by omega,hr⟩

theorem body_run (ev : Evaluations C I r s w E) (h : Space C s w)
    (hj : j < C.count) (hm : Header C j m) :
    ∃ u t, Run I r s w (body C.checks E) m u t ∧ t ≤ cost C E j ∧ Outcome C j u := by
  obtain ⟨v,t,run,ht,reg,flag,h₁,_⟩ := call_run (new := 11) (old := 8)
    ev.a h.a h hj trivial hm (by decide) (by decide) (by decide) (by decide) hm.a
  have hs := h.registers
  unfold cost
  by_cases hv : v 4 = 0
  · obtain ⟨u,b,rr,hb,hr⟩ := second_run ev h hj reg (flag.mp hv) h₁
    have branch : Run I r s w (.test 4 (second C.checks E) advance) v u (b+3) :=
      .test (by omega) (by rw [ite_eq_left hv];exact rr)
    rw [ite_eq_left (flag.mp hv)]
    exact ⟨_,_,.seq run branch,by omega,hr⟩
  · obtain ⟨u,rr,hr⟩ := advance_run I r h hj reg (fun g => hv (flag.mpr g.1))
    have branch : Run I r s w (.test 4 (second C.checks E) advance) v u 36 :=
      .test (by omega) (by rw [ite_eq_right hv];exact rr)
    rw [ite_eq_right (mt flag.mpr hv)]
    exact ⟨_,_,.seq run branch,by omega,hr⟩

def prefixCost (C : Context M) (E : Stages) (j : ℕ) : ℕ → ℕ
  | 0 => cost C E j + 7
  | k+1 => cost C E j + 4 + prefixCost C E (j+1) k

theorem scan_to (ev : Evaluations C I r s w E) (h : Space C s w)
    (hm : Header C j m) (k : ℕ) (hj : j+k < C.count)
    (hit : Good C (j+k)) (early : ∀ i, j ≤ i → i < j+k → ¬Good C i) :
    ∃ u t, Run I r s w (scan C.checks E) m u t ∧ t ≤ prefixCost C E j k ∧ Done C (j+k) u := by
  have hs := h.registers
  induction k generalizing j m with
  | zero =>
    obtain ⟨u,t,hr,ht,hout⟩ := body_run ev h (by omega : j < C.count) hm
    have done := hout.1 hit
    have stop : Run I r s w (scan C.checks E) u u 3 := .stop (by omega) done.stop
    refine ⟨_,_,.next (by omega) (by rw [hm.left];omega) hr stop,?_,done⟩
    rw [prefixCost]
    omega
  | succ k ih =>
    obtain ⟨u,t,hr,ht,hout⟩ := body_run ev h (by omega : j < C.count) hm
    have he : j+k.succ = j+1+k := by omega
    have hn := hout.2 (early j le_rfl (by omega))
    rw [he] at hit ⊢
    obtain ⟨v,b,rr,hb,done⟩ := ih hn (by omega) hit (fun i h₁ h₂ => early i (by omega) (by omega))
    refine ⟨_,_,.next (by omega) (by rw [hm.left];omega) hr rr,?_,done⟩
    rw [prefixCost]
    omega

end Word3.Rank.ScanRam
