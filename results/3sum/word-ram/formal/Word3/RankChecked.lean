import Word3.RankStatic

/-! Some relocated score kernels need the global magnitude invariant
before entry. This is a strengthening of the *execution* theorem for the
existing instruction tree. The invariant is propagated through actual
branch and loop runs, including all rejected candidates. -/

namespace Word3.Rank.ScanRam
open Word3.Ram Finset
variable {M : Type} {I m : Store} {r s w j p d K : ℕ} {C : Context M} {E : Stages}

def CheckedEvaluates (C : Context M) (I : Store) (r s w : ℕ) (e : Evaluation)
    (T : Test M) (mask : M → Prop) : Prop :=
  ∀ j < C.count, mask (C.row j) → ∀ m, Fits w m → Header C j m →
    ∃ out t, Run I r s w e.code m out t ∧ t ≤ e.price j ∧
      out 0 = ↑(T.value (C.row j)) ∧ C.data out ∧ ∀ i, 5 ≤ i → i < 14 → out i = m i

structure CheckedEvaluations (C : Context M) (I : Store) (r s w : ℕ) (E : Stages) : Prop where
  a : CheckedEvaluates C I r s w E.a C.checks.first (fun _ => True)
  b : CheckedEvaluates C I r s w E.b C.checks.second C.checks.first.Pass
  c : CheckedEvaluates C I r s w E.c C.checks.third C.checks.Reached

theorem checked_call_run {e : Evaluation} {T : Test M} {mask : M → Prop}
    (eval : CheckedEvaluates C I r s w e T mask) (width : GoodWidth w T) (h : Space C s w)
    (hj : j < C.count) (ok : mask (C.row j)) (fit : Fits w m) (hm : Header C j m)
    {old new : ℕ} (ho : 8 ≤ old) (ho' : old ≤ 10) (hn : 11 ≤ new) (hn' : new ≤ 13)
    (read : m old = ↑T.before) :
    ∃ out t, Run I r s w (call e T old new) m out t ∧ t ≤ e.price j + 119 ∧
      Header C j out ∧ (out 4 = 0 ↔ T.Pass (C.row j)) ∧
      out new = ↑(T.value (C.row j)) ∧ ∀ i, 11 ≤ i → i < new → out i = m i := by
  obtain ⟨u,t,hr,ht,hval,hdata,hpres⟩ := eval j hj ok m fit hm
  have hs := h.registers
  have hw := h.width
  let v := set u 1 T.before
  let z := set v new (T.value (C.row j))
  have r₁ : Run I r s w (.atom (.copy 1 old)) u v 16 :=
    DotRam.atom_value (i := .copy 1 old) (z := ↑T.before)
      (by simp [Instr.access];omega) ((hpres old (by omega) (by omega)).trans read)
      (by rw [Int.natAbs_natCast];exact width.old (C.row j))
  have hv : v 0 = ↑(T.value (C.row j)) := (set_ne _ _ (by decide)).trans hval
  have r₂ : Run I r s w (.atom (.copy new 0)) v z 16 :=
    DotRam.atom_value (i := .copy new 0) (z := ↑(T.value (C.row j)))
      (by simp [Instr.access];omega) hv
      (by rw [Int.natAbs_natCast];exact width.val _)
  have hz₀ : z 0 = ↑(T.value (C.row j)) := (set_ne _ _ (by omega)).trans hv
  have hz₁ : z 1 = ↑T.before := (set_ne _ _ (by omega)).trans (set_same _ _ _)
  obtain ⟨out,run,flag,keep⟩ := GateRam.run_test (s := s) I r (by omega) T (C.row j)
    width.fits (by omega) hz₀ hz₁
  have preserved (i) (h₀ : 5 ≤ i) (hne : i ≠ new) : out i = u i :=
    (keep i (Or.inr h₀)).trans ((set_ne _ _ hne).trans (set_ne _ _ (by omega)))
  have lower (i) (h₀ : 5 ≤ i) (h₁ : i < new) : out i = m i :=
    (preserved i h₀ h₁.ne).trans (hpres i h₀ (by omega))
  have rd := C.frame (u := out) hdata (fun i hi => preserved _ (by omega) (by omega))
  refine ⟨_,_,.seq hr (.seq r₁ (.seq r₂ run)),by omega,?_,flag,
    (keep _ (Or.inr (by omega))).trans (set_same _ _ _), fun i hi h' => lower i (by omega) h'⟩
  exact ⟨(lower _ (by decide) (by omega)).trans hm.left,(lower _ (by decide) (by omega)).trans hm.curr,
    (lower _ (by decide) (by omega)).trans hm.one,(lower _ (by decide) (by omega)).trans hm.a,
    (lower _ (by decide) (by omega)).trans hm.b,(lower _ (by decide) (by omega)).trans hm.c,rd⟩

theorem checked_third_run (ev : CheckedEvaluations C I r s w E) (h : Space C s w)
    (hj : j < C.count) (fit : Fits w m) (hm : Header C j m) (ok : C.checks.Reached (C.row j))
    (h₁ : m 11 = ↑(C.checks.first.value (C.row j)))
    (h₂ : m 12 = ↑(C.checks.second.value (C.row j))) :
    ∃ u t, Run I r s w (third C.checks E) m u t ∧ t ≤ thirdCost E j ∧ Outcome C j u := by
  obtain ⟨v,t,run,ht,reg,flag,h₃,hprev⟩ := checked_call_run (new := 13) (old := 10)
    ev.c h.c h hj ok fit hm (by decide) (by decide) (by decide) (by decide) hm.c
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


theorem checked_second_run (ev : CheckedEvaluations C I r s w E) (h : Space C s w)
    (hj : j < C.count) (fit : Fits w m) (hm : Header C j m) (ok : C.checks.first.Pass (C.row j))
    (h₁ : m 11 = ↑(C.checks.first.value (C.row j))) :
    ∃ u t, Run I r s w (second C.checks E) m u t ∧ t ≤ secondCost C E j ∧ Outcome C j u := by
  obtain ⟨v,t,run,ht,reg,flag,h₂,hprev⟩ := checked_call_run (new := 12) (old := 9)
    ev.b h.b h hj ok fit hm (by decide) (by decide) (by decide) (by decide) hm.b
  have hs := h.registers
  unfold secondCost
  by_cases hv : v 4 = 0
  · obtain ⟨u,b,rr,hb,hr⟩ := checked_third_run ev h hj (run.safe fit) reg ⟨ok,flag.mp hv⟩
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

theorem checked_body_run (ev : CheckedEvaluations C I r s w E) (h : Space C s w)
    (hj : j < C.count) (fit : Fits w m) (hm : Header C j m) :
    ∃ u t, Run I r s w (body C.checks E) m u t ∧ t ≤ cost C E j ∧ Outcome C j u := by
  obtain ⟨v,t,run,ht,reg,flag,h₁,_⟩ := checked_call_run (new := 11) (old := 8)
    ev.a h.a h hj trivial fit hm (by decide) (by decide) (by decide) (by decide) hm.a
  have hs := h.registers
  unfold cost
  by_cases hv : v 4 = 0
  · obtain ⟨u,b,rr,hb,hr⟩ := checked_second_run ev h hj (run.safe fit) reg (flag.mp hv) h₁
    have branch : Run I r s w (.test 4 (second C.checks E) advance) v u (b+3) :=
      .test (by omega) (by rw [ite_eq_left hv];exact rr)
    rw [ite_eq_left (flag.mp hv)]
    exact ⟨_,_,.seq run branch,by omega,hr⟩
  · obtain ⟨u,rr,hr⟩ := advance_run I r h hj reg (fun g => hv (flag.mpr g.1))
    have branch : Run I r s w (.test 4 (second C.checks E) advance) v u 36 :=
      .test (by omega) (by rw [ite_eq_right hv];exact rr)
    rw [ite_eq_right (mt flag.mpr hv)]
    exact ⟨_,_,.seq run branch,by omega,hr⟩

theorem checked_scan_to (ev : CheckedEvaluations C I r s w E) (h : Space C s w)
    (fit : Fits w m) (hm : Header C j m) (k : ℕ) (hj : j+k < C.count)
    (hit : Good C (j+k)) (early : ∀ i, j ≤ i → i < j+k → ¬Good C i) :
    ∃ u t, Run I r s w (scan C.checks E) m u t ∧ t ≤ prefixCost C E j k ∧ Done C (j+k) u := by
  have hs := h.registers
  induction k generalizing j m with
  | zero =>
    obtain ⟨u,t,hr,ht,hout⟩ := checked_body_run ev h (by omega : j < C.count) fit hm
    have done := hout.1 hit
    have stop : Run I r s w (scan C.checks E) u u 3 := .stop (by omega) done.stop
    refine ⟨_,_,.next (by omega) (by rw [hm.left];omega) hr stop,?_,done⟩
    rw [prefixCost]
    omega
  | succ k ih =>
    obtain ⟨u,t,hr,ht,hout⟩ := checked_body_run ev h (by omega : j < C.count) fit hm
    have he : j+k.succ = j+1+k := by omega
    have hn := hout.2 (early j le_rfl (by omega))
    rw [he] at hit ⊢
    obtain ⟨v,b,rr,hb,done⟩ := ih (hr.safe fit) hn (by omega) hit (fun i h₁ h₂ => early i (by omega) (by omega))
    refine ⟨_,_,.next (by omega) (by rw [hm.left];omega) hr rr,?_,done⟩
    rw [prefixCost]
    omega

theorem checked_from_pick (ev : CheckedEvaluations C I r s w E) (h : Space C s w)
    (fit : Fits w m) (hm : Header C 0 m) {i : M} (picked : Test.pick C.checks.first C.checks.second
      C.checks.third ((List.range C.count).map C.row) = some i) :
    ∃ u t j, Run I r s w (scan C.checks E) m u t ∧ t ≤ whole C E ∧
      j < C.count ∧ C.row j = i ∧ Done C j u ∧
      ∀ k < j, ¬Good C k := by
  obtain ⟨hi,j,hj,he,hpre⟩ := List.find?_eq_some_iff_getElem.mp picked
  have hlt : j < C.count := by simpa using hj
  have heq : C.row j = i := by simpa using he
  have ok : Good C j := by
    unfold Good
    rw [heq]
    exact (Test.check_true _ _ _ _).mp hi
  have hn (k : ℕ) (hk : k < j) : ¬Good C k := by
    intro hgood
    have he' := hpre k hk
    rw [List.getElem_map,List.getElem_range,(Test.check_true _ _ _ _).mpr hgood] at he'
    contradiction
  obtain ⟨u,t,run,ht,done⟩ := checked_scan_to ev h fit hm j (by omega) (by simpa using ok)
    (fun k _ h' => hn k (by omega))
  refine ⟨_,_,j,run,?_,hlt,heq,by simpa using done,hn⟩
  have bound := ht.trans (prefix_bound C E 0 j)
  simp only [Nat.zero_add] at bound
  exact bound.trans (Nat.add_le_add_right
    (sum_le_sum_of_subset (range_mono (Nat.succ_le_of_lt hlt))) _)

variable [hp : Fact p.Prime]

theorem checked_menu_run {R : Checks (Index p d K)} {P : Payload} (hR : R.Sound)
    (ev : CheckedEvaluations (menuContext p d K R P) I r s w E)
    (h : Space (menuContext p d K R P) s w) (fit : Fits w m) (hm : Header (menuContext p d K R P) 0 m) :
    let D := menuContext p d K R P
    ∃ u t j, Run I r s w (scan R E) m u t ∧ t ≤ whole D E ∧
      j < FieldRam.height p d K ∧ FieldRam.atRow p d K j = chooseIndex p d K R ∧
      Done D j u ∧ ∀ k < j, ¬Good D k := by
  have pick := (chooseIndex_spec hR).1
  rw [FieldRam.row_order] at pick
  exact checked_from_pick ev h fit hm pick

end Word3.Rank.ScanRam
