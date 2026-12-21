import Word3.DirectStep

namespace Word3.Direct
open Ram

variable {x : Instance} {n κ h w : ℕ} {m : Store} {k : Fin x.c} {i : Fin x.a}

theorem sweep_b (hx : Admissible x n κ h) (hw : Wide κ h n w)
    (hi : m 3 = i.val) (hk : m 2 = k.val)
    (ha : Acc x (hits x k (i.val+1) 0) m) :
    tmp.Ends (box x n w) inner m (innerTime x.b) fun y =>
      Acc x (hits x k i.val 0) y ∧ Keep m y 4 9 := by
  let Inv (j : ℕ) (y : Store) := y 4 = (j:ℤ) ∧ j ≤ x.b ∧
    Acc x (hits x k i.val j) y ∧ Keep m y 4 9
  have rd : Reads x n w m (header 2) x.b := Reads.head (by decide) hw.control hx.lengthB rfl
  have start : Inv x.b (Ram.set m 4 x.b) := by
    refine ⟨set_same ..,le_rfl,?_,Keep.store m _ (by decide) (by decide)⟩
    rw [wrap]
    exact ha.same (fun _ h _ => set_ne _ _ (by omega))
  have step : ∀ j < x.b, ∀ y, Inv (j+1) y →
      tmp.Ends (box x n w) check (Ram.set y 4 (j:ℤ)) 1800 (Inv j) := by
    rintro j hj y ⟨_,_,a,g⟩
    have a' : Acc x (hits x k i.val (j+1)) (Ram.set y 4 (j:ℤ)) :=
      a.same (fun _ h _ => set_ne _ _ (by omega))
    have e : Ram.set y 4 (j:ℤ) 3 = i.val := (set_ne _ _ (by decide : 3 ≠ 4)).trans
      ((g _ (.inl (by decide))).trans hi)
    have z : Ram.set y 4 (j:ℤ) 2 = k.val := (set_ne _ _ (by decide : 2 ≠ 4)).trans
      ((g _ (.inl (by decide))).trans hk)
    have r := one_run (j:=⟨j,hj⟩) hx hw e (set_same ..) z a'
    apply r.imp
    rintro y' ⟨a'',g'⟩
    exact ⟨(g' 4 (.inl (by decide))).trans (set_same ..),hj.le,a'',
      (g.trans (Keep.store _ _ (by decide) (by decide))).trans
        (g'.expand (by decide) (by decide))⟩
  have run := tmp.down_ok (i:=4) (j:=x.b)
    (by simp [box,device,directWords]; omega) (.inl (by decide))
    (by simp [tmp,Temp.span,box,device,directWords];omega)
    rd.ok (by simp [tmp,Temp.span,header,Term.height,imm,box,device,directWords];omega)
    rd.val start (fun _ _ h => h.1) step
  exact run.imp fun _ h => h.2.2

theorem sweep_a (hx : Admissible x n κ h) (hw : Wide κ h n w)
    (hk : m 2 = k.val) (ha : Acc x ∅ m) :
    tmp.Ends (box x n w) middle m (middleTime x.a x.b) fun y =>
      Acc x (hits x k 0 0) y ∧ Keep m y 3 9 := by
  let Inv (i : ℕ) (y : Store) := y 3 = (i:ℤ) ∧ i ≤ x.a ∧
    Acc x (hits x k i 0) y ∧ Keep m y 3 9
  have rd : Reads x n w m (header 1) x.a := Reads.head (by decide) hw.control hx.lengthA rfl
  have start : Inv x.a (Ram.set m 3 x.a) := by
    refine ⟨set_same ..,le_rfl,?_,Keep.store m _ (by decide) (by decide)⟩
    rw [empty]
    exact ha.same (fun _ h _ => set_ne _ _ (by omega))
  have step : ∀ i < x.a, ∀ y, Inv (i+1) y →
      tmp.Ends (box x n w) inner (Ram.set y 3 (i:ℤ)) (innerTime x.b) (Inv i) := by
    rintro i hi y ⟨_,_,a,g⟩
    have a' : Acc x (hits x k (i+1) 0) (Ram.set y 3 (i:ℤ)) :=
      a.same (fun _ h _ => set_ne _ _ (by omega))
    have z : Ram.set y 3 (i:ℤ) 2 = k.val := (set_ne _ _ (by decide : 2 ≠ 3)).trans
      ((g _ (.inl (by decide))).trans hk)
    have r := sweep_b (i:=⟨i,hi⟩) hx hw (set_same ..) z a'
    apply r.imp
    rintro y' ⟨a'',g'⟩
    exact ⟨(g' 3 (.inl (by decide))).trans (set_same ..),hi.le,a'',
      (g.trans (Keep.store _ _ (by decide) (by decide))).trans
        (g'.expand (by decide) (by decide))⟩
  have run := tmp.down_ok (i:=3) (j:=x.a)
    (by simp [box,device,directWords]; omega) (.inl (by decide))
    (by simp [tmp,Temp.span,box,device,directWords];omega)
    rd.ok (by simp [tmp,Temp.span,header,Term.height,imm,box,device,directWords];omega)
    rd.val start (fun _ _ h => h.1) step
  exact run.imp fun _ h => h.2.2

end Word3.Direct
