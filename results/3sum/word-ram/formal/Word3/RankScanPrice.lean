import Word3.RankScanBody
import Word3.RankApplyBounds

namespace Word3.Rank.ScanRam
open Word3.Ram Finset
variable {M : Type} {I m : Store} {r s w j k p d K : ℕ} {C : Context M} {E : Stages}

def payable (C : Context M) (E : Stages) (j : ℕ) :=
  E.a.price j + 406 +
    (if C.checks.first.Pass (C.row j) then E.b.price j else 0) +
    (if C.checks.first.Pass (C.row j) ∧ C.checks.second.Pass (C.row j)
      then E.c.price j else 0)

theorem cost_bound (C : Context M) (E : Stages) (j : ℕ) :
    cost C E j + 4 ≤ payable C E j := by
  by_cases ha : C.checks.first.Pass (C.row j) <;>
    by_cases hb : C.checks.second.Pass (C.row j) <;>
    simp [cost,secondCost,thirdCost,payable,ha,hb] <;> omega

theorem prefix_bound (C : Context M) (E : Stages) (j k : ℕ) :
    prefixCost C E j k ≤ (∑ i ∈ range (k+1), payable C E (j+i)) + 3 := by
  induction k generalizing j with
  | zero =>
    simp [prefixCost]
    have := cost_bound C E j
    omega
  | succ k ih =>
    rw [prefixCost,sum_range_succ']
    have h := ih (j+1)
    have he (i : ℕ) : j+(i+1) = j+1+i := by omega
    have hs : (∑ i ∈ range (k+1), payable C E (j+(i+1))) =
        ∑ i ∈ range (k+1), payable C E (j+1+i) :=
      sum_congr rfl fun i _ => congrArg (payable C E) (he i)
    rw [hs,Nat.add_zero]
    have := cost_bound C E j
    have hc : cost C E j + 4 ≤ payable C E (j+0) := this
    exact (Nat.add_le_add hc h).trans (by rw [← Nat.add_assoc,Nat.add_comm (payable C E (j+0))])

def whole (C : Context M) (E : Stages) := (∑ i ∈ range C.count, payable C E i) + 3

theorem from_pick (ev : Evaluations C I r s w E) (h : Space C s w)
    (hm : Header C 0 m) {i : M} (picked : Test.pick C.checks.first C.checks.second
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
  obtain ⟨u,t,run,ht,done⟩ := scan_to ev h hm j (by omega) (by simpa using ok)
    (fun k _ h' => hn k (by omega))
  refine ⟨_,_,j,run,?_,hlt,heq,by simpa using done,hn⟩
  have bound := ht.trans (prefix_bound C E 0 j)
  simp only [Nat.zero_add] at bound
  exact bound.trans (Nat.add_le_add_right
    (sum_le_sum_of_subset (range_mono (Nat.succ_le_of_lt hlt))) _)

theorem three_fit (h : GateRam.AllFit w (C.checks))
    (hs : 14 ≤ s) (hw : s ≤ w) (hn : C.count ≤ w)
    (h₁ : 0 < C.checks.first.denominator) (h₂ : 0 < C.checks.second.denominator)
    (h₃ : 0 < C.checks.third.denominator) (g₁ : 0 < C.checks.first.gain)
    (g₂ : 0 < C.checks.second.gain) (g₃ : 0 < C.checks.third.gain) : Space C s w :=
  ⟨hs,hw,hn,⟨h.first,h₁,g₁⟩,⟨h.second,h₂,g₂⟩,⟨h.third,h₃,g₃⟩⟩

variable [hp : Fact p.Prime]

structure Payload where
  data : Store → Prop
  frame : ∀ {m u}, data m → (∀ a, 14 ≤ a → u a = m a) → data u

def menuContext (p d K : ℕ) (R : Checks (Index p d K)) (P : Payload) : Context (Index p d K) :=
  ⟨R,FieldRam.height p d K,FieldRam.atRow p d K,P.data,P.frame⟩

theorem menu_run {R : Checks (Index p d K)} {P : Payload} (hR : R.Sound)
    (ev : Evaluations (menuContext p d K R P) I r s w E)
    (h : Space (menuContext p d K R P) s w) (hm : Header (menuContext p d K R P) 0 m) :
    let D := menuContext p d K R P
    ∃ u t j, Run I r s w (scan R E) m u t ∧ t ≤ whole D E ∧
      j < FieldRam.height p d K ∧ FieldRam.atRow p d K j = chooseIndex p d K R ∧
      Done D j u ∧ ∀ k < j, ¬Good D k := by
  have pick := (chooseIndex_spec hR).1
  rw [FieldRam.row_order] at pick
  exact from_pick ev h hm pick

end Word3.Rank.ScanRam
