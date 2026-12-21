import Word3.RankProjector

/-! The mark pass writes only the flag and count arrays. The memory
needed by the subsequent weighted monomial kernel remains available. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition Grouped Collision
variable {E : Type} {p k s w y z budget : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {P : J.Final} {m : Store} {parts : Parts}
variable {S : Returns E p J.dim J.ell}

theorem markBoth_state (I : Store) (r : ℕ) (valid : J.Valid) (reg : J.Regions s w)
    (room : J.tmp+J.power ≤ s) (state : J.State J.l J.t P m) :
    ∃ out t, Run I r s w (markBoth k) m out t ∧ t ≤ J.markingPrice ∧
      J.State J.l J.t P out ∧ J.Delivered P m out := by
  have ord := reg.order
  have hf : J.flags+J.total = J.M := by unfold flags;have := reg.full;omega
  have hl : J.O ≤ J.flags := Nat.le_add_right _ _
  have hp₀ := reg.posEnd
  have ha := valid.admissible.lengthA
  have hb := valid.admissible.lengthB
  have hn : J.total = J.x.a+J.x.b+J.x.c := rfl
  obtain ⟨u,ru,empty,fu⟩ := clearFlags_run I r reg state.fixed
  have h₀ : J.persistent m u := by
    intro i hi _ ho
    change i < J.flags ∨ J.M ≤ i at ho
    exact fu.middle hi (by omega)
  have st := h₀.state valid reg state
  have dir := st.fixed.directory
  have ca : cursor 26 27 J.positions (primaries J.x.A).length J.tmp u :=
    ⟨⟨by decide,by omega,dir.aPos⟩,by decide,by omega,dir.aCount⟩
  have ma : cursor 0 (header k+16) 0 J.x.a J.tmp u :=
    ⟨rfl,by omega,by omega,st.fixed.saved.a⟩
  obtain ⟨v,tv,rv,cv,left,gv⟩ := flagSide_run I r valid reg room st J.x.A J.D.x ha
    (by omega) st.offsets.left (by omega) (by omega) J.read_left ca ma
  have h₁ : J.persistent u v := by
    intro i hi hu ho
    change i < J.flags ∨ J.M ≤ i at ho
    exact gv i hi hu (by omega)
  have st' := h₁.state valid reg st
  have dir' := st'.fixed.directory
  have cb : cursor 29 30 (J.positions+J.n) (primaries J.x.B).length J.tmp v :=
    ⟨⟨by decide,by omega,dir'.bPos⟩,by decide,by omega,dir'.bCount⟩
  have mb : cursor (header k+16) (header k+17) J.x.a J.x.b J.tmp v := by
    refine ⟨?_,by omega,by omega,st'.fixed.saved.b⟩
    rw [ite_eq_right (by omega : header k+16 ≠ 0)]
    exact ⟨by omega,by omega,st'.fixed.saved.a⟩
  obtain ⟨out,to',ro,co,right,go⟩ := flagSide_run I r valid reg room st' J.x.B J.D.y hb
    (by omega) st'.offsets.right (by omega) (by omega) J.read_right cb mb
  have h₂ : J.persistent v out := by
    intro i hi hu ho
    change i < J.flags ∨ J.M ≤ i at ho
    exact go i hi hu (by omega)
  have frame := (h₀.trans h₁).trans h₂
  refine ⟨_,_,.seq ru (.seq rv ro),by unfold markingPrice;omega,
    frame.state valid reg state,(frame.fixed reg).inputs,(frame.state valid reg state).labels,?_,right,?_⟩
  · intro i
    have hv := left i
    rw [Nat.zero_add] at hv
    exact (go (J.flags+i.val) (by omega) (by omega) (by omega)).trans hv
  intro i
  let x := J.x.a+J.x.b+i.val
  have he : x < J.total := by unfold x;omega
  have hl' : J.x.a+J.x.b ≤ x := Nat.le_add_right _ _
  exact (go (J.flags+x) (by omega) (by omega) (by omega)).trans
    ((gv _ (by omega) (by omega) (by omega)).trans (empty x he))

theorem projector_state (valid : J.Valid) (fit : J.Widths s w budget)
    (room : J.tmp+J.power ≤ s)
    (sv : S.Valid) (sb : 8^J.t * S.total ≤ budget)
    (input : J.Given m) (safe : Word3.Ram.Fits w m)
    (calls : J.Calls m (J.x.tape J.n) (inputWords J.n) s w S parts y z) :
    let Q := J.D.finish k J.h J.l S J.t
    ∃ out t, Run (J.x.tape J.n) (inputWords J.n) s w (parts.program p k J.b J.κ) m out t ∧
      t ≤ J.totalPrice parts y z ∧ J.State J.l J.t Q.1 out ∧
      J.Delivered Q.1 m out ∧ Word3.Ram.Fits w out ∧
      J.D.AC Q.1 J.n k ∧ Q.2.Valid ∧ Q.2.total*p^J.t ≤ 8^J.t*S.total := by
  obtain ⟨u,t,ru,cu,h⟩ := select_run valid fit sv sb input safe calls
  obtain ⟨out,t',rr,cv,post,done⟩ :=
    markBoth_state (J.x.tape J.n) (inputWords J.n) valid (fit.toFits.regions valid) room h.state
  have run := Run.seq ru rr
  exact ⟨_,_,run,Nat.add_le_add_right (Nat.add_le_add cu cv) _,post,
    ⟨h.prior.trans done.kept,done.labels,done.flags⟩,run.safe safe,
    Data.finish_bound valid.project valid.sizes valid.rank J.h J.l sv J.t⟩

omit hp in
theorem power_bound (h : p^(J.h+J.l) ≤ z^15168005) (t : p^J.t ≤ z^6227201) :
    J.power ≤ z^21395206 := by
  rw [power,pow_add p (J.h+J.l),show (21395206:ℕ) = 15168005+6227201 by decide,pow_add z]
  exact Nat.mul_le_mul h t

private theorem power_area {u v z a b s : ℕ} (h : v ≤ z^a) (hz : 0 < z)
    (hi : a ≤ b) (area : u+z^b ≤ s) : u+v ≤ s :=
  (Nat.add_le_add_left (h.trans (Nat.pow_le_pow_right hz hi)) u).trans area

theorem flag_room (h : p^(J.h+J.l) ≤ z^15168005) (t : p^J.t ≤ z^6227201)
    (hz : 0 < z) (area : J.tmp+z^26604804 ≤ s) :
    J.tmp+J.power ≤ s := by
  have hi : (21395206 : ℕ) ≤ 26604804 := by decide
  exact power_area (power_bound (J := J) h t) hz hi area

end Word3.Rank.Deploy.Job
