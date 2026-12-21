import Word3.RankInstall

namespace Word3.Rank.Deploy.Job
open Word3.Ram Partition Packed
variable {p k s w j a b c : ℕ} [hp : Fact p.Prime] {J : Job p k} {m : Store}

theorem extend_high (I : Store) (r : ℕ) (valid : J.Valid) (fit : J.Amount s w)
    {P : Plan p J.dim a (b+c)} (state : J.State b c P m)
    (ordinal : m 6 = j) (hj : j < J.H) (ha : a < J.h) :
    ∃ out time, Run I r s w (install p k 0) m out time ∧ time ≤ installTicks p J.n ∧
      J.State b c (P.highStep (J.row j)) out ∧ J.control m out := by
  have ord := (fit.toFits.regions valid).order
  have := J.matrix_layout
  have cur : Cursor k 0 p a J.O m :=
    ⟨state.counts.high,state.counts.hsize,state.fixed.saved.high⟩
  obtain ⟨u,t,run,cost,h⟩ := install_run I r valid fit state ordinal hj
    (P.highStep_refines _) (by decide : 0 < 3) cur le_rfl (by omega) (by omega)
    (old := J.HCode P) (fun _ => pack_lt _) state.labels.high
  refine ⟨u,t,run,cost,⟨h.fixed,h.offsets,h.ids,⟨?_,?_,?_⟩,⟨h.count,?_,?_,h.power,?_,?_⟩⟩,h.inputs⟩
  · intro i
    rw [h.label]
    exact congrArg (Nat.cast : ℕ → ℤ) (prepend_pack P.high (J.row j) (J.all i)).symm
  · exact fun i => (h.same _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (state.labels.middle i)
  · exact fun i => (h.same _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (state.labels.tail i)
  all_goals
    apply Eq.trans (h.same _ (by omega) (by omega) (by omega) (by omega) (by omega))
    first | exact state.counts.middle | exact state.counts.tail |
      exact state.counts.dsize | exact state.counts.tsize

theorem extend_middle (I : Store) (r : ℕ) (valid : J.Valid) (fit : J.Amount s w)
    {P : Plan p J.dim a (b+0)} (state : J.State b 0 P m)
    (ordinal : m 6 = j) (hj : j < J.H) (hb : b < J.l) :
    ∃ out time, Run I r s w (install p k 1) m out time ∧ time ≤ installTicks p J.n ∧
      J.State (b+1) 0 (P.lowStep (J.row j)) out ∧ J.control m out := by
  have ord := (fit.toFits.regions valid).order
  have := J.matrix_layout
  have cur : Cursor k 1 p b (J.O+J.total) m :=
    ⟨state.counts.middle,state.counts.dsize,state.fixed.saved.middle⟩
  obtain ⟨u,t,run,cost,h⟩ := install_run I r valid fit state ordinal hj
    (P.lowStep_refines _) (by decide : 1 < 3) cur (by omega) (by omega) (by omega)
    (old := J.DCode b 0 P) (fun _ => pack_lt _) state.labels.middle
  refine ⟨u,t,run,cost,⟨h.fixed,h.offsets,h.ids,⟨?_,?_,?_⟩,⟨?_,h.count,?_,?_,h.power,?_⟩⟩,h.inputs⟩
  · exact fun i => (h.same _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (state.labels.high i)
  · intro i
    rw [h.label]
    unfold DCode
    rw [middle_all (J := J),middle_all (J := J)]
    exact congrArg (Nat.cast : ℕ → ℤ) (prepend_pack P.low (J.row j) (J.all i)).symm
  · intro i
    rw [h.same _ (by omega) (by omega) (by omega) (by omega) (by omega),state.labels.tail i]
    unfold TCode
    rw [Subsingleton.elim (tailMap b 0 P (J.all i))
      (tailMap (b+1) 0 (P.lowStep (J.row j)) (J.all i))]
  all_goals
    apply Eq.trans (h.same _ (by omega) (by omega) (by omega) (by omega) (by omega))
    first | exact state.counts.high | exact state.counts.tail |
      exact state.counts.hsize | exact state.counts.tsize

theorem extend_tail (I : Store) (r : ℕ) (valid : J.Valid) (fit : J.Amount s w)
    {P : Plan p J.dim a (b+c)} (state : J.State b c P m)
    (ordinal : m 6 = j) (hj : j < J.H) (hc : c < J.t) :
    ∃ out time, Run I r s w (install p k 2) m out time ∧ time ≤ installTicks p J.n ∧
      J.State b (c+1) (P.lowStep (J.row j)) out ∧ J.control m out := by
  have ord := (fit.toFits.regions valid).order
  have := J.matrix_layout
  have cur : Cursor k 2 p c (J.O+2*J.total) m :=
    ⟨state.counts.tail,state.counts.tsize,state.fixed.saved.tail⟩
  obtain ⟨u,t,run,cost,h⟩ := install_run I r valid fit state ordinal hj
    (P.lowStep_refines _) (by decide : 2 < 3) cur (by omega) (by omega) (by omega)
    (old := J.TCode b c P) (fun _ => pack_lt _) state.labels.tail
  refine ⟨u,t,run,cost,⟨h.fixed,h.offsets,h.ids,⟨?_,?_,?_⟩,⟨?_,?_,h.count,?_,?_,h.power⟩⟩,h.inputs⟩
  · exact fun i => (h.same _ (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (state.labels.high i)
  · intro i
    rw [h.same _ (by omega) (by omega) (by omega) (by omega) (by omega),state.labels.middle i]
    unfold DCode
    rw [middle_step]
  · intro i
    rw [h.label]
    unfold TCode
    rw [tail_prepend (J := J)]
    exact congrArg (Nat.cast : ℕ → ℤ) (prepend_pack _ _ _).symm
  all_goals
    apply Eq.trans (h.same _ (by omega) (by omega) (by omega) (by omega) (by omega))
    first | exact state.counts.high | exact state.counts.middle |
      exact state.counts.hsize | exact state.counts.dsize

end Word3.Rank.Deploy.Job
