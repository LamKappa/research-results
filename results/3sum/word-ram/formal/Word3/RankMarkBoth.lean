import Word3.RankFlagSide

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Partition Grouped Collision
variable {p k s w : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {P : J.Final} {m u : Store}

def markBoth (k : ℕ) : Code :=
  .seq (clearFlags k) <|
  .seq (flagSide k 26 27 0 (header k+16))
    (flagSide k 29 30 (header k+16) (header k+17))

def markingPrice (J : Job p k) := J.total*54+2*J.sidePrice+75

omit hp in
theorem read_left (J : Job p k) (i : Fin J.x.a) :
    J.all ⟨0+i.val,by change 0+i.val < J.total;unfold total Raw.total;omega⟩ =
      J.D.x (J.x.A i) := by
  have he : (⟨0+i.val,by unfold Raw.total;omega⟩ : Fin (Raw.total J.x)) =
      Fin.castAdd J.x.c (Fin.castAdd J.x.b i) := Fin.ext (by simp)
  rw [he]
  simp only [all,Raw.allVectors,Fin.append_left,Function.comp_apply]

omit hp in
theorem read_right (J : Job p k) (i : Fin J.x.b) :
    J.all ⟨J.x.a+i.val,by unfold Raw.total;omega⟩ = J.D.y (J.x.B i) := by
  change J.all (Fin.castAdd J.x.c (Fin.natAdd J.x.a i)) = _
  simp only [all,Raw.allVectors,Fin.append_left,Fin.append_right,Function.comp_apply]

omit hp in
theorem read_target (J : Job p k) (i : Fin J.x.c) :
    J.all ⟨J.x.a+J.x.b+i.val,by unfold Raw.total;omega⟩ = J.D.z (J.x.C i) := by
  change J.all (Fin.natAdd (J.x.a+J.x.b) i) = _
  simp only [all,Raw.allVectors,Fin.append_right,Function.comp_apply]

theorem markBoth_run (I : Store) (r : ℕ) (valid : J.Valid) (reg : J.Regions s w)
    (room : J.tmp+J.power ≤ s) (state : J.State J.l J.t P m) :
    ∃ out t, Run I r s w (markBoth k) m out t ∧ t ≤ J.markingPrice ∧
      J.Delivered P m out := by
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
    (frame.fixed reg).inputs,(frame.state valid reg state).labels,?_,right,?_⟩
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

end Word3.Rank.Deploy.Job
