import Word3.RankStamp

/-! One accepted ordinal updates both forms of the partition, using the
same physical menu row throughout. No assumption on the ordinal other
than membership in the computed menu is needed for this update. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram Partition Packed
variable {p k s w f n j dest a b c a' b' : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m u : Store} {P : Plan p J.dim a (b+c)}
variable {Q : Plan p J.dim a' b'}

def install (p k f : ℕ) : Code := .seq (rebuild p) (stamp p k f)
def installTicks (p n : ℕ) := rebuildTicks p n+3*n*139+178

def control (J : Job p k) (m u : Store) : Prop :=
  J.unchanged m u ∧ Partition.preserve m u ∧
    ∀ i, i = header k+12 ∨ header k+33 ≤ i ∧ i < reps k → u i = m i

structure Installed (J : Job p k) (Q : Plan p J.dim a' b')
    (f n j dest : ℕ) (old : Fin J.total → ℕ) (m u : Store) : Prop where
  fixed : J.Cache u
  offsets : J.Offsets u
  ids : J.Classes Q u
  inputs : J.control m u
  count : u (header k+8+f) = ↑(n+1)
  power : u (header k+24+f) = ↑(p^(n+1))
  label : ∀ i : Fin J.total, u (dest+i.val) = ↑(((J.row j) (J.all i)).val*p^n+old i)
  same : ∀ i, header k ≤ i → i < J.M → i ≠ header k+8+f → i ≠ header k+24+f →
    i < dest ∨ dest+J.total ≤ i → u i = m i

theorem install_run (I : Store) (r : ℕ) (valid : J.Valid) (fit : J.Amount s w)
    (state : J.State b c P m) (ordinal : m 6 = j) (hj : j < J.H)
    (href : P.Refines Q (J.row j)) (hf : f < 3)
    (cur : Cursor k f p n dest m) (hd : J.O ≤ dest) (he : dest+J.total ≤ J.M)
    (hn : n < J.h+J.l+J.t) {old : Fin J.total → ℕ} (hold : ∀ i, old i < p^n)
    (hv : ∀ i : Fin J.total, m (dest+i.val) = ↑(old i)) :
    ∃ out time, Run I r s w (install p k f) m out time ∧ time ≤ installTicks p J.n ∧
      J.Installed Q f n j dest old m out := by
  have reg := fit.toFits.regions valid
  have ord := reg.order
  have count := reg.rawLength
  have hw : p^(n+1) ≤ w := (Nat.pow_le_pow_right hp.out.pos hn).trans fit.label
  obtain ⟨u,t,ru,cu,ids,pa,fa⟩ := rebuild_run I r valid fit state ordinal hj href
  have guard : J.preserve m u := by
    intro i hi
    have h := preserved_above reg hi
    exact fa i (by omega) (by omega) (by omega)
  have cache := state.fixed.move valid reg guard
  have addr (i) (hi : header k ≤ i) (he : i < J.ids) : u i = m i :=
    fa i (by omega) (by omega) (by omega)
  have cursor : Cursor k f p n dest u :=
    ⟨(addr _ (by omega) (by omega)).trans cur.count,
      (addr _ (by omega) (by omega)).trans cur.power,
      (addr _ (by omega) (by omega)).trans cur.address⟩
  have hU (i : Fin J.total) : u (dest+i.val) = ↑(old i) :=
    (addr _ (by omega) (by omega)).trans (hv i)
  obtain ⟨out,t',rr,cv,h⟩ := stamp_run I r reg hf cache hj ((pa 6 (by decide) (by decide)).trans ordinal)
    cursor hd he hw hold hU
  have strict : J.preserve u out := by
    intro i hi
    unfold retainedSlot inputSlot at hi
    exact h.frame _ (by omega) (by omega) (by omega) (by omega)
  have fixed (i) (hi : header k ≤ i) (hu : i < J.M)
      (hc : i ≠ header k+8+f) (hp : i ≠ header k+24+f)
      (hl : i < dest ∨ dest+J.total ≤ i) : out i = m i :=
    (h.frame i (by omega) hc hp hl).trans (addr i hi (by omega))
  refine ⟨_,_,.seq ru rr,by unfold installTicks;omega,
    cache.move valid reg strict,offsets_move reg valid state.offsets ?_,
    ids.move valid reg ?_,⟨(guard.trans strict).inputs,?_,?_⟩,h.count,h.power,h.label,fixed⟩
  · intro i hi hu
    exact (h.frame _ (by omega) (by omega) (by omega) (by omega)).trans
      (fa _ (by omega) hu (by omega))
  · exact fun i hi hu => h.frame _ (by omega) (by omega) (by omega) (by omega)
  · exact fun i hi hu => (h.frame i (Or.inl ⟨hi,hu⟩) (by omega) (by omega) (by omega)).trans
      (pa i hi hu)
  exact fun i hi => fixed _ (by omega) (by omega) (by omega) (by omega) (by omega)

theorem tail_prepend (P : Plan p J.dim a (b+c)) (r : Row p J.dim) :
    tailMap b (c+1) (P.lowStep r) = Plan.prepend (tailMap b c P) r := by
  apply LinearMap.ext
  intro v
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change (Fin.cons (r v) (P.low v) : Dig p (b+c+1))
      (Fin.succ (⟨i.val,by omega⟩ : Fin (b+c))) = _
    rw [Fin.cons_succ]
    rfl

theorem middle_all (P : Plan p J.dim a (b+0)) : middleMap b 0 P = P.low := by
  apply LinearMap.ext
  intro v
  funext i
  change P.low v ⟨0+i.val,by omega⟩ = _
  simp

end Word3.Rank.Deploy.Job
