import Word3.RankScanTable

/-! The three actual kinds of score comparison satisfy the register,
magnitude and constant-operand conditions of the scan. -/

namespace Word3.Rank.ScanRam
open Word3.Ram
variable {M A E : Type} {s w w' p n d h l k ell B : ℕ} [hp : Fact p.Prime]

theorem grow_fit {t : Test M} (hv : GateRam.FitsTest w t) (h : w ≤ w') :
    GateRam.FitsTest w' t := fun i =>
  ⟨(hv i).denominator.trans h,(hv i).numerator.trans h,(hv i).left.trans h,(hv i).right.trans h⟩

theorem grow_all {R : Checks M} (hv : GateRam.AllFit w R) (h : w ≤ w') :
    GateRam.AllFit w' R := ⟨grow_fit hv.first h,grow_fit hv.second h,grow_fit hv.third h⟩

structure Limits (p d n k B s w : ℕ) : Prop where
  registers : 14 ≤ s
  width : s ≤ w
  indices : FieldRam.height p d (2*k) ≤ w
  gate : GateRam.limit p n d k B ≤ w

variable [DecidableEq A] {D : Data A p d}

theorem high_space (hs : Limits p d n k B s w) (hn : D.Sizes n)
    (P : Plan p d h l) (U : Payload) :
    Space (menuContext p d (2*k) (D.highChecks P k) U) s w :=
  three_fit (grow_all (GateRam.safe_high hn P k B) hs.gate) hs.registers hs.width hs.indices
    hp.out.pos (Nat.pow_pos hp.out.pos) (Nat.pow_pos hp.out.pos) (by change 0<1;decide)
    hp.out.pos hp.out.pos

theorem middle_space (hs : Limits p d n k B s w) (hn : D.Sizes n)
    (P : Plan p d h l) (U : Payload) :
    Space (menuContext p d (2*k) (D.middleChecks P k) U) s w :=
  three_fit (grow_all (GateRam.safe_middle hn P k B) hs.gate) hs.registers hs.width hs.indices
    hp.out.pos (Nat.pow_pos hp.out.pos) (Nat.pow_pos hp.out.pos) (by change 0<1;decide)
    hp.out.pos (by change 0<1;decide)

theorem tail_space (hs : Limits p d n k B s w) (hn : D.Sizes n)
    {S : Returns E p d ell} (hB : S.total ≤ B) (P : Plan p d h l) (U : Payload) :
    Space (menuContext p d (2*k) (D.tailChecks P S k) U) s w :=
  three_fit (grow_all (GateRam.safe_tail hn P k hB) hs.gate) hs.registers hs.width hs.indices
    hp.out.pos hp.out.pos (Nat.pow_pos hp.out.pos) (by change 0<1;decide)
    (by change 0<1;decide) (by change 0<1;decide)

variable {I m : Store} {r : ℕ}

def Cached (m : Store) (A B C : ℕ) := m 11 = A ∧ m 12 = B ∧ m 13 = C

theorem done_cache {C : Context M} {j : ℕ} (h : Done C j m) :
    Cached m (C.checks.first.value (C.row j)) (C.checks.second.value (C.row j))
      (C.checks.third.value (C.row j)) := ⟨h.a,h.b,h.c⟩

theorem high_scan (hs : Limits p d n k B s w) (hn : D.Sizes n) (hd : D.Valid) (hk : 0 < k)
    (P : Plan p d h l) (U : Payload) (T : Stages)
    (ev : Evaluations (menuContext p d (2*k) (D.highChecks P k) U) I r s w T)
    (hm : Header (menuContext p d (2*k) (D.highChecks P k) U) 0 m) :
    let Q := D.highNext P k
    let C := menuContext p d (2*k) (D.highChecks P k) U
    ∃ out t j, Run I r s w (scan C.checks T) m out t ∧ t ≤ whole C T ∧
      j < C.count ∧ C.row j = chooseIndex p d (2*k) C.checks ∧ Done C j out ∧
      (∀ i < j, ¬Good C i) ∧ Cached out (D.collision Q) (D.bucket Q k) (D.cert Q k) := by
  obtain ⟨out,t,j,run,ht,hj,he,hend,early⟩ :=
    menu_run (Data.high_sound P hd hk) ev (high_space hs hn P U) hm
  refine ⟨out,t,j,run,ht,hj,he,hend,early,?_⟩
  have hc := done_cache hend
  simp only [menuContext,he] at hc
  exact hc

theorem middle_scan (hs : Limits p d n k B s w) (hn : D.Sizes n) (hd : D.Valid) (hk : 0 < k)
    (P : Plan p d h l) (U : Payload) (T : Stages)
    (ev : Evaluations (menuContext p d (2*k) (D.middleChecks P k) U) I r s w T)
    (hm : Header (menuContext p d (2*k) (D.middleChecks P k) U) 0 m) :
    let Q := D.middleNext P k
    let C := menuContext p d (2*k) (D.middleChecks P k) U
    ∃ out t j, Run I r s w (scan C.checks T) m out t ∧ t ≤ whole C T ∧
      j < C.count ∧ C.row j = chooseIndex p d (2*k) C.checks ∧ Done C j out ∧
      (∀ i < j, ¬Good C i) ∧ Cached out (D.collision Q) (D.bucket Q k) (D.cert Q k) := by
  obtain ⟨out,t,j,run,ht,hj,he,hend,early⟩ :=
    menu_run (Data.middle_sound P hd hk) ev (middle_space hs hn P U) hm
  refine ⟨out,t,j,run,ht,hj,he,hend,early,?_⟩
  have hc := done_cache hend
  simp only [menuContext,he] at hc
  exact hc

theorem tail_scan (hs : Limits p d n k B s w) (hn : D.Sizes n) (hd : D.Valid) (hk : 0 < k)
    {S : Returns E p d ell} (hv : S.Valid) (hB : S.total ≤ B)
    (P : Plan p d h l) (U : Payload) (T : Stages)
    (ev : Evaluations (menuContext p d (2*k) (D.tailChecks P S k) U) I r s w T)
    (hm : Header (menuContext p d (2*k) (D.tailChecks P S k) U) 0 m) :
    let Q := D.tailNext P S k
    let C := menuContext p d (2*k) (D.tailChecks P S k) U
    ∃ out t j, Run I r s w (scan C.checks T) m out t ∧ t ≤ whole C T ∧
      j < C.count ∧ C.row j = chooseIndex p d (2*k) C.checks ∧ Done C j out ∧
      (∀ i < j, ¬Good C i) ∧ Cached out (D.collision Q.1) Q.2.total (D.cert Q.1 k) := by
  obtain ⟨out,t,j,run,ht,hj,he,hend,early⟩ :=
    menu_run (Data.tail_sound P hd hv hk) ev (tail_space hs hn hB P U) hm
  refine ⟨out,t,j,run,ht,hj,he,hend,early,?_⟩
  have hc := done_cache hend
  simp only [menuContext,he] at hc
  exact hc

end Word3.Rank.ScanRam
