import Word3.Realize

/-! Resource rules for fixed syntactic loops and sequential phases.
Neither a loop bound nor a predicate may be a mathematical function
unless a charged program has put its value in memory. -/
namespace Word3.Ram.Temp

def Ends (T : Temp) (D : Device) (c : Code) (m : Store) (cost : Nat) (P : Store → Prop) : Prop :=
  ∃ n, T.Realizes D c m n cost ∧ P n

variable {T : Temp} {D : Device} {m n : Store} {a b : Code} {i j t u : Nat}
  {P Q : Store → Prop}

theorem Realizes.ends (h : T.Realizes D a m n t) (p : P n) : T.Ends D a m t P :=
  ⟨n,h,p⟩

theorem Ends.exec (h : T.Ends D a m t P) :
    Achieves D a m t (fun x => ∃ n, P n ∧ T.Same n x) := by
  obtain ⟨n,r,p⟩ := h
  exact r.exec.imp (fun _ g => ⟨n,p,g⟩)

theorem Ends.seq (h : T.Ends D a m t P) (k : ∀ n, P n → T.Ends D b n u Q) :
    T.Ends D (.seq a b) m (t+u+1) Q := by
  obtain ⟨n,r,p⟩ := h
  obtain ⟨x,s,q⟩ := k n p
  exact (r.seq s).ends q

theorem Ends.le (h : T.Ends D a m t P) (ht : t ≤ u) : T.Ends D a m u P := by
  obtain ⟨n,r,p⟩ := h
  exact (r.le ht).ends p

theorem Ends.imp (h : T.Ends D a m t P) (k : ∀ x, P x → Q x) : T.Ends D a m t Q := by
  obtain ⟨n,r,p⟩ := h
  exact r.ends (k _ p)

theorem Ends.skip (p : P m) : T.Ends D .skip m 1 P := Realizes.skip.ends p

theorem Ends.loop {Inv : Nat → Store → Prop} {f : Nat → Nat}
    (hi : i < D.words) (vi : T.visible i) (base : ∀ m, Inv 0 m → m i = 0)
    (hf : 3 ≤ f 0)
    (step : ∀ z < j, ∀ x, Inv (z+1) x → x i ≠ 0 ∧
      ∃ v, T.Ends D a x v (Inv z) ∧ v + f z + 4 ≤ f (z+1))
    (hm : Inv j m) : T.Ends D (.loop i a) m (f j) (Inv 0) := by
  induction j generalizing m with
  | zero =>
    refine ⟨m,?_,hm⟩
    intro x h
    exact ⟨x,3,.stop hi ((h.on vi).trans (base _ hm)),hf,h⟩
  | succ j ih =>
    obtain ⟨hnz,v,⟨x,r,hx⟩,cost⟩ := step j (Nat.lt_succ_self _) _ hm
    obtain ⟨y,s,hy⟩ := ih (fun z hz => step _ (by omega)) hx
    refine ⟨y,?_,hy⟩
    intro w hw
    obtain ⟨a',ta,ra,ha,sa⟩ := r _ hw
    obtain ⟨b',tb,rb,hb,sb⟩ := s _ sa
    have hne : w i ≠ 0 := fun h => hnz ((hw.on vi).symm.trans h)
    exact ⟨_,_,.next hi hne ra rb,by omega,sb⟩

def dec (T : Temp) (i : Nat) := T.assign i (.op .sub (.reg i) (.constant 1))

def down (T : Temp) (i : Nat) (bound : Term) (body : Code) :=
  Code.seq (T.assign i bound) (.loop i (.seq (T.dec i) body))

def downTime (bound : Term) (j t : Nat) := bound.charge+21+(t+88)*j

theorem dec_ok (hi : i < D.words) (vi : T.visible i)
    (st : T.span D 2) (hm : m i = ((j+1 : Nat) : Int)) (hj : j+1 ≤ D.limit) :
    T.Realizes D (T.dec i) m (set m i (j:Int)) 67 := by
  have r : Term.Ready D m T.lo T.hi (.op .sub (.reg i) (.constant 1)) := by
    simp only [Term.Ready,Term.val,Op.eval,hm]
    exact ⟨⟨hi,vi,by omega⟩,by omega,by omega⟩
  have h := T.assign_ok r st hi
  have hv : ((j+1:Nat):Int) - 1 = (j:Int) := by omega
  simpa only [Term.val,Op.eval,hm,hv,dec,Term.charge] using h

theorem down_ok {Inv : Nat → Store → Prop} {bound : Term}
    (hi : i < D.words) (vi : T.visible i) (st : T.span D 2)
    (b : bound.Ready D m T.lo T.hi) (hsize : T.span D bound.height)
    (val : bound.val D.input m = (j:Int))
    (init : Inv j (set m i (j:Int)))
    (count : ∀ z, ∀ n, Inv z n → n i = (z:Int))
    (step : ∀ z < j, ∀ x, Inv (z+1) x →
      T.Ends D a (set x i (z:Int)) t (Inv z)) :
    T.Ends D (T.down i bound a) m (downTime bound j t) (Inv 0) := by
  have h₀ := T.assign_ok b hsize hi
  rw [val] at h₀
  have bj := b.width
  rw [val] at bj
  unfold down
  refine Ends.le ((h₀.ends init).seq (u := 3+(t+88)*j) ?_) (by unfold downTime; omega)
  intro n hn
  apply Ends.loop (Inv := Inv) (f := fun z => 3+(t+88)*z) (j := j) hi vi
    (fun m h => count 0 m h) (by omega) _ hn
  intro z hz x hx
  have hix := count _ _ hx
  have dec' := T.dec_ok hi vi st hix (by omega)
  refine ⟨by omega,67+t+1,?_,by rw [Nat.mul_succ]; omega⟩
  obtain ⟨y,r,hy⟩ := step z hz _ hx
  exact (dec'.seq r).ends hy

end Word3.Ram.Temp
