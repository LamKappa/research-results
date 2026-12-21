import Word3.RankBinEvaluate

/-! Traverse all coordinate ordinals, accumulating exactly the B score
on one side and leaving the previous tags intact. -/

namespace Word3.Rank.BinData
open Word3.Ram DotRam Finset
variable {A : Type} [DecidableEq A] {p d k s w c t N z : ℕ} [hp : Fact p.Prime]
variable {L : Layout A p d} {m : Store}

def attempt (p k : ℕ) [Fact p.Prime] : Code :=
  .seq (inspect k) (.test 55 .skip (evaluate p k))

def advance : Code :=
  .seq (.atom (.bin 46 .add 46 48)) (.atom (.bin 47 .sub 47 48))

def scan (p k : ℕ) [Fact p.Prime] := Code.loop 47 (.seq (attempt p k) advance)

namespace Layout

def each (L : Layout A p d) (hd : 0 < d) (k i : ℕ) := atOrdinal hd (L.term (k := k)) i

theorem term_le (L : Layout A p d) (z : Frame d k) :
    L.term z ≤ limit p k L.count := by
  unfold term contribution limit
  calc
    _ ≤ ∑ _ ∈ range L.count, (p^k)^k*(L.count+1)^k := by
      apply sum_le_sum
      intro e _
      let f := frequencies L.side.items.toFinset L.x L.side.key z e
      have h (y : Dig p k) : f y ≤ L.count+1 :=
        (frequency_le _ _ _ _ _ _).trans ((List.toFinset_card_le _).trans (Nat.le_succ _))
      rw [← Terms.value_eq (Terms.digitEnum p k) _ _ score_bit]
      apply (Terms.value_le _ h _).trans
      have h' := Terms.chosen_le (Terms.digitEnum p k) (score p k)
      rw [source_type_count] at h'
      exact Nat.mul_le_mul_right _ h'
    _ = _ := by simp

theorem each_le (L : Layout A p d) (hd : 0 < d) (k i : ℕ) :
    L.each hd k i ≤ limit p k L.count := by
  unfold each atOrdinal
  cases he : asFrame (digits hd k i) with
  | none => exact Nat.zero_le _
  | some z => exact L.term_le z

theorem attempt_run (I : Store) (r : ℕ) (h : L.Ready m) (fit : L.Fits k s w)
    (h₄₁ : m 41 = c) (h₄₆ : m 46 = t) (ht : t ≤ w)
    (hlim : c + limit p k L.count ≤ w) :
    ∃ out u, Run I r s w (attempt p k) m out u ∧
      u ≤ k*85+56+cost p k L.count ∧ out 41 = ↑(c + L.each fit.dim k t) ∧
      ∀ j, L.fixed k j → out j = m j := by
  have hstart := fit.start
  have hright := fit.right
  obtain ⟨v,run,good,coords,keep⟩ := inspect_run I r fit.word
    (by omega : 60+k ≤ s) fit.dim ht fit.dimWord h.dim h₄₆ h.one
  have same (j) (hj : L.fixed k j) : v j = m j :=
    keep _ (by unfold fixed Safe at hj;omega)
  have hv : L.Ready v := h.move fit (fun j hj => same _ (Or.inl hj))
  have hv₄₁ : v 41 = c := (keep _ (Or.inl (by decide))).trans h₄₁
  by_cases hz : v 55 = 0
  · have hbranch : Run I r s w (.test 55 .skip (evaluate p k)) v v 4 :=
      .test (by omega) (by rw [ite_eq_left hz];exact .skip)
    have hno := mt good.mpr (not_not.mpr hz)
    have hcost : 1 ≤ cost p k L.count := by unfold cost;omega
    refine ⟨_,_,.seq run hbranch,by omega,?_,same⟩
    rw [each,atOrdinal_none fit.dim _ t hno,Nat.add_zero]
    exact hv₄₁
  obtain ⟨f,hf⟩ := frame_sorted.mpr (good.mp hz)
  have hcoords : Coordinates v 60 (coord f) := (asFrame_iff.mp hf) ▸ coords
  obtain ⟨u,time,ru,hcost,he,hpres⟩ := evaluate_run I r hv fit f hcoords hv₄₁ hlim
  have hbranch : Run I r s w (.test 55 .skip (evaluate p k)) v u (time+3) :=
    .test (by omega) (by rw [ite_eq_right hz];exact ru)
  refine ⟨_,_,.seq run hbranch,by omega,?_,fun j hj => (hpres _ hj).trans (same _ hj)⟩
  rw [each,atOrdinal,hf]
  exact he

omit [DecidableEq A] hp in
theorem advance_run (I : Store) (r : ℕ) (h : L.Ready m) (fit : L.Fits k s w)
    (ht : m 46 = t) (hz : m 47 = ↑(z+1)) (hw : t+(z+1) ≤ w) :
    ∃ out, Run I r s w advance m out 33 ∧ out 46 = ↑(t+1) ∧ out 47 = z ∧
      out 41 = m 41 ∧ L.Steady k m out := by
  have := fit.start
  have := fit.right
  let v := set m 46 (↑(t+1) : ℤ)
  let u := set v 47 z
  have r₁ : Run I r s w (.atom (.bin 46 .add 46 48)) m v 16 :=
    atom_value (i := .bin 46 .add 46 48) (z := ↑(t+1)) (by simp [Instr.access];omega)
      (by rw [Instr.value,ht,h.one,Op.eval];omega) (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.bin 47 .sub 47 48)) v u 16 :=
    atom_value (i := .bin 47 .sub 47 48) (z := ↑z) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,v,Ram.set,hz,h.one]) (by rw [Int.natAbs_natCast];omega)
  refine ⟨u,.seq r₁ r₂,(set_ne _ _ (by decide)).trans (set_same _ _ _),set_same _ _ _,
    (set_ne _ _ (by decide)).trans (set_ne _ _ (by decide)),?_⟩
  intro j hj
  unfold Safe at hj
  exact (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))

end Layout
end Word3.Rank.BinData
