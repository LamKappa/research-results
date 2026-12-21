import Word3.RankTrial

namespace Word3.Rank.Deploy.Job
open Word3.Ram Partition Packed
variable {p k s w j a b c : ℕ} [hp : Fact p.Prime] {J : Job p k} {m source origin : Store}

theorem trial_high (I : Store) (r : ℕ) (valid : J.Valid) (fit : J.Amount s w)
    {P : Plan p J.dim a (b+c)} (state : J.Trial source origin 0 b c P m)
    (ordinal : m 6 = j) (hj : j < J.H) (ha : a < J.h) :
    ∃ out time, Run I r s w (stamp p k 0) m out time ∧ time ≤ J.total*139+177 ∧
      J.Trial source origin 0 b c (P.highStep (J.row j)) out := by
  have reg := fit.toFits.regions valid
  have ord := reg.order
  have hflags : J.flags = J.O+3*J.total := rfl
  have := J.matrix_layout
  have cur : Cursor k 0 p a J.O m :=
    ⟨state.counts.high,state.counts.hsize,state.fixed.saved.high⟩
  obtain ⟨u,t,run,cost,h⟩ := stamp_run I r reg
    (by decide : 0 < 3) state.fixed hj ordinal cur le_rfl (by omega) (Nat.le_trans (Nat.pow_le_pow_right hp.out.pos
      (by omega : a+1 ≤ J.h+J.l+J.t)) fit.label)
    (old := J.HCode P) (fun _ => pack_lt _) state.labels.high
  refine ⟨u,t,run,cost,h.next valid reg (by decide) (by omega) (by omega) state ⟨?_,?_,?_⟩ ⟨h.count,?_,?_,h.power,?_,?_⟩⟩
  · intro i
    rw [h.label]
    exact congrArg (Nat.cast : ℕ → ℤ) (prepend_pack P.high (J.row j) (J.all i)).symm
  · exact fun i => (h.frame _ (by omega) (by omega) (by omega) (by omega)).trans
      (state.labels.middle i)
  · exact fun i => (h.frame _ (by omega) (by omega) (by omega) (by omega)).trans
      (state.labels.tail i)
  all_goals
    apply Eq.trans (h.frame _ (by omega) (by omega) (by omega) (by omega))
    first | exact state.counts.middle | exact state.counts.tail |
      exact state.counts.dsize | exact state.counts.tsize

theorem trial_middle (I : Store) (r : ℕ) (valid : J.Valid) (fit : J.Amount s w)
    {P : Plan p J.dim a (b+0)} (state : J.Trial source origin 1 b 0 P m)
    (ordinal : m 6 = j) (hj : j < J.H) (hb : b < J.l) :
    ∃ out time, Run I r s w (stamp p k 1) m out time ∧ time ≤ J.total*139+177 ∧
      J.Trial source origin 1 (b+1) 0 (P.lowStep (J.row j)) out := by
  have reg := fit.toFits.regions valid
  have ord := reg.order
  have hflags : J.flags = J.O+3*J.total := rfl
  have := J.matrix_layout
  have cur : Cursor k 1 p b (J.O+J.total) m :=
    ⟨state.counts.middle,state.counts.dsize,state.fixed.saved.middle⟩
  obtain ⟨u,t,run,cost,h⟩ := stamp_run I r reg
    (by decide : 1 < 3) state.fixed hj ordinal cur (by omega) (by omega) (Nat.le_trans (Nat.pow_le_pow_right hp.out.pos
      (by omega : b+1 ≤ J.h+J.l+J.t)) fit.label)
    (old := J.DCode b 0 P) (fun _ => pack_lt _) state.labels.middle
  refine ⟨u,t,run,cost,h.next valid reg (by decide) (by omega) (by omega) state ⟨?_,?_,?_⟩ ⟨?_,h.count,?_,?_,h.power,?_⟩⟩
  · exact fun i => (h.frame _ (by omega) (by omega) (by omega) (by omega)).trans
      (state.labels.high i)
  · intro i
    rw [h.label]
    unfold DCode
    rw [middle_all (J := J),middle_all (J := J)]
    exact congrArg (Nat.cast : ℕ → ℤ) (prepend_pack P.low (J.row j) (J.all i)).symm
  · intro i
    rw [h.frame _ (by omega) (by omega) (by omega) (by omega),state.labels.tail i]
    unfold TCode
    rw [Subsingleton.elim (tailMap b 0 P (J.all i))
      (tailMap (b+1) 0 (P.lowStep (J.row j)) (J.all i))]
  all_goals
    apply Eq.trans (h.frame _ (by omega) (by omega) (by omega) (by omega))
    first | exact state.counts.high | exact state.counts.tail |
      exact state.counts.hsize | exact state.counts.tsize

theorem trial_tail (I : Store) (r : ℕ) (valid : J.Valid) (fit : J.Amount s w)
    {P : Plan p J.dim a (b+c)} (state : J.Trial source origin 2 b c P m)
    (ordinal : m 6 = j) (hj : j < J.H) (hc : c < J.t) :
    ∃ out time, Run I r s w (stamp p k 2) m out time ∧ time ≤ J.total*139+177 ∧
      J.Trial source origin 2 b (c+1) (P.lowStep (J.row j)) out := by
  have reg := fit.toFits.regions valid
  have ord := reg.order
  have hflags : J.flags = J.O+3*J.total := rfl
  have := J.matrix_layout
  have cur : Cursor k 2 p c (J.O+2*J.total) m :=
    ⟨state.counts.tail,state.counts.tsize,state.fixed.saved.tail⟩
  obtain ⟨u,t,run,cost,h⟩ := stamp_run I r reg
    (by decide : 2 < 3) state.fixed hj ordinal cur (by omega) (by omega) (Nat.le_trans (Nat.pow_le_pow_right hp.out.pos
      (by omega : c+1 ≤ J.h+J.l+J.t)) fit.label)
    (old := J.TCode b c P) (fun _ => pack_lt _) state.labels.tail
  refine ⟨u,t,run,cost,h.next valid reg (by decide) (by omega) (by omega) state ⟨?_,?_,?_⟩ ⟨?_,?_,h.count,?_,?_,h.power⟩⟩
  · exact fun i => (h.frame _ (by omega) (by omega) (by omega) (by omega)).trans
      (state.labels.high i)
  · intro i
    rw [h.frame _ (by omega) (by omega) (by omega) (by omega),state.labels.middle i]
    unfold DCode
    rw [middle_step]
  · intro i
    rw [h.label]
    unfold TCode
    rw [tail_prepend (J := J)]
    exact congrArg (Nat.cast : ℕ → ℤ) (prepend_pack _ _ _).symm
  all_goals
    apply Eq.trans (h.frame _ (by omega) (by omega) (by omega) (by omega))
    first | exact state.counts.high | exact state.counts.middle |
      exact state.counts.hsize | exact state.counts.dsize

end Word3.Rank.Deploy.Job
