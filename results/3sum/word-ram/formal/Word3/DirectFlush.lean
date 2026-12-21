import Word3.DirectRow

namespace Word3.Direct
open Ram
variable {x : Instance} {n κ h w : ℕ} {m : Store} {k : Fin x.c}

theorem flush_run (hx : Admissible x n κ h) (hw : Wide κ h n w)
    (hk : m 2 = k.val) (ha : Acc x (hits x k 0 0) m) :
    tmp.Ends (box x n w) flush m 1803 fun z =>
      Select.row x k (four z (ptr x k)) ∧ Keep m z (ptr x k) (ptr x k+4) := by
  let a := ptr x k
  have hp : 64 ≤ a := by unfold a ptr start;omega
  let put (v : Store) (j : ℕ) := Ram.set v (a+j) (m (5+j))
  have step (v : Store) (j : ℕ) (hj : j < 4) (f : Keep m v a (a+4)) :
      tmp.Realizes (box x n w) (report j) v (put v j) 450 ∧ Keep m (put v j) a (a+4) :=
    ⟨report_run hx hw ((f 2 (.inl (by omega))).trans hk) hj
      (f (5+j) (.inl (by omega))) (ha.fits hx hw j hj),
      f.trans (Keep.store _ _ (by omega) (by omega))⟩
  obtain ⟨r0,h0⟩ := step m 0 (by decide) (Keep.refl _ _ _)
  obtain ⟨r1,h1⟩ := step _ 1 (by decide) h0
  obtain ⟨r2,h2⟩ := step _ 2 (by decide) h1
  obtain ⟨r3,h3⟩ := step _ 3 (by decide) h2
  apply (r0.seq (r1.seq (r2.seq r3))).ends
  refine ⟨?_,h3⟩
  have he : four (put (put (put (put m 0) 1) 2) 3) a = four m 5 := by
    simp [four,put,Ram.set]
  rw [show ptr x k = a from rfl,he]
  exact ha.done

theorem target_run (hx : Admissible x n κ h) (hw : Wide κ h n w)
    (hk : m 2 = k.val) :
    tmp.Ends (box x n w) oneTarget m (oneTime x.a x.b) fun z =>
      Select.row x k (four z (ptr x k)) ∧ z 2 = k.val ∧ (∀ i ≥ ptr x k + 4, z i = m i) := by
  have cleanM := clean (x:=x) (w:=w) (n:=n) m
  have hfr : Keep m (set4 m 0 0 0 0) 3 9 := by
    intro i hi
    simp [set4,Ram.set,show i ≠ 5 by omega,show i ≠ 6 by omega,
      show i ≠ 7 by omega,show i ≠ 8 by omega]
  have ok := sweep_a hx hw ((hfr _ (by decide : 2 < 3 ∨ 9 ≤ 2)).trans hk)
    (empty_acc _ _)
  obtain ⟨y,r,a,fr⟩ := ok
  have live := hfr.trans fr
  obtain ⟨z,g,p,hg⟩ := flush_run hx hw ((live 2 (.inl (by decide))).trans hk) a
  have hptr : 64 ≤ ptr x k := by unfold ptr start;omega
  apply ((cleanM.seq (r.seq g)).le (by unfold oneTime;omega)).ends
  exact ⟨p, (hg 2 (.inl (by omega))).trans ((live 2 (.inl (by decide))).trans hk),
    fun i hi => (hg i (.inr hi)).trans (live i (.inr (by omega)))⟩

theorem scan_run (hx : Admissible x n κ h) (hw : Wide κ h n w) (m : Store) :
    tmp.Ends (box x n w) scan m (passTime x)
      fun z => ∀ k : Fin x.c, Select.row x k (four z (ptr x k)) := by
  let Inv (t : ℕ) (y : Store) := y 2 = (t:ℤ) ∧
    ∀ k : Fin x.c, t ≤ k.val → Select.row x k (four y (ptr x k))
  have read : Reads x n w m (header 3) x.c :=
    Reads.head (by decide) hw.control hx.lengthC rfl
  have start : Inv x.c (Ram.set m 2 (x.c:ℤ)) := ⟨set_same ..,fun _ h => by omega⟩
  have step : ∀ i < x.c, ∀ y, Inv (i+1) y →
      tmp.Ends (box x n w) oneTarget (Ram.set y 2 (i:ℤ)) (oneTime x.a x.b) (Inv i) := by
    rintro i hi y ⟨_,sent⟩
    apply (target_run (k:=⟨i,hi⟩) hx hw (set_same ..)).imp
    rintro z ⟨row,c,f⟩
    refine ⟨c,?_⟩
    intro k hk
    by_cases e : i = k.val
    · have he : (⟨i,hi⟩ : Fin x.c) = k := Fin.ext e
      rwa [he] at row
    have hkeep (j : ℕ) (hj : ptr x k ≤ j) : z j = y j := by
      have hg : ptr x ⟨i,hi⟩ + 4 ≤ j := by unfold ptr at *;dsimp;omega
      exact (f j hg).trans (set_ne _ _ (by unfold ptr Word3.Direct.start at hj;omega))
    have eq : four z (ptr x k) = four y (ptr x k) := by
      unfold four
      rw [hkeep _ le_rfl,hkeep _ (by omega),hkeep _ (by omega),hkeep _ (by omega)]
    rw [eq]
    exact sent k (by omega)
  have run := tmp.down_ok (j:=x.c) (i:=2)
    (by simp [box,device,directWords];omega) (.inl (by decide))
    (by simp [tmp,Temp.span,box,device,directWords];omega)
    read.ok (by simp [tmp,Temp.span,header,Term.height,imm,box,device,directWords];omega)
    read.val start (fun _ _ h => h.1) step
  exact run.imp fun _ h k => h.2 k (Nat.zero_le _)

end Word3.Direct
