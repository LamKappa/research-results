import Word3.Relocate

set_option autoImplicit false
namespace Word3.Ram.Relocate

variable {D : Device} {B s i : Nat} {x y m : Store} {a : Instr}

theorem mark (r : Area D B s) (f : Frame B x m) (fit : Fits D.limit m) (hi : i < s) :
    Achieves D (check i) x 84 fun y =>
      Frame B y m ∧ saved B x y ∧ y 1 = m i := by
  have u := reg r f fit hi
  obtain ⟨hB,hs,hw⟩ := r
  have v := T.assign_ok (i:=1) u.1 (by simp [T,Temp.span,slot,addr,Term.height];omega) (by omega)
  rw [u.2] at v
  apply v.exec.imp
  intro z h
  refine ⟨⟨(h 0 (.inl (by decide))).trans ((set_ne _ _ (by decide : 0 ≠ 1)).trans f.base),
    ?_⟩,?_,(h 1 (.inl (by decide))).trans (set_same ..)⟩
  · funext j
    exact (h _ (.inr (show 9 ≤ B+j by omega))).trans
      ((set_ne _ _ (by omega)).trans (reads f j))
  · intro j hj _
    exact (h _ (.inr hj)).trans (set_ne _ _ (by omega))

theorem step (r : Area D B s) (f : Frame B x m) (fit : Fits D.limit m)
    (ha : a.access s D.length m) (hv : (a.value D.input m).natAbs ≤ D.limit) :
    Achieves D (program (.atom a)) x 300 fun y =>
      Frame B y (a.step D.input m) ∧ saved B x y := by
  have p := dest r f fit ha
  have v := answer r f fit ha hv
  obtain ⟨hB,hs,hw⟩ := r
  have idx := Instr.bound ha
  have st : T.span D (max (destination a).height ((value a).height+1)) := by
    unfold Temp.span
    exact ⟨by cases a <;> simp [T,destination,value,slot,pointer,addr,Term.height],by change 9 ≤ D.words;omega⟩
  have act := T.store_ok p.1 v.1 st (by rw [p.2];exact ⟨by omega,by omega⟩)
  rw [p.2,v.2,Int.toNat_natCast] at act
  apply (act.le (u:=300) (by cases a <;> simp [destination,value,slot,pointer,addr,Term.charge])).exec.imp
  intro z h
  refine ⟨⟨(h 0 (.inl (by decide))).trans
    ((set_ne _ _ (by omega : 0 ≠ B+a.dest m)).trans f.base),?_⟩,?_⟩
  · funext j
    apply (h _ (.inr (show 9 ≤ B+j by omega))).trans
    simp [Instr.step,set,reads f]
  · intro j hj hk
    exact (h _ (.inr hj)).trans (set_ne _ _ (by omega))

end Word3.Ram.Relocate
