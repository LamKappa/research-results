import Word3.Compile

/-! Specifications on the visible memory outside a fixed scratch interval.
The instruction tree is always part of the goal. -/
namespace Word3.Ram

structure Temp where
  lo : Nat
  hi : Nat

namespace Temp

def Same (T : Temp) (m n : Store) := Keep m n T.lo T.hi

def visible (T : Temp) (i : Nat) := Term.External T.lo T.hi i

def span (T : Temp) (D : Device) (size : Nat) :=
  T.lo + size ≤ T.hi ∧ T.hi ≤ D.words

def Realizes (T : Temp) (D : Device) (c : Code) (m n : Store) (cost : Nat) :=
  ∀ x, T.Same m x → Achieves D c x cost (T.Same n)

variable {T : Temp} {D : Device} {m n x y : Store} {c a b : Code} {i j t u : Nat}

theorem Same.on (h : T.Same m n) (hi : T.visible i) : n i = m i := h i hi

theorem Same.refl (T : Temp) (m : Store) : T.Same m m := Keep.refl m T.lo T.hi 

theorem Same.trans (h : T.Same m n) (k : T.Same n x) : T.Same m x := Keep.trans h k

theorem Same.symm (h : T.Same m n) : T.Same n m := fun i hi => (h i hi).symm

theorem Same.set (h : T.Same m n) (i : Nat) (v : Int) :
    T.Same (Ram.set m i v) (Ram.set n i v) := by
  intro j hj
  simp [Ram.set,h j hj]

theorem Realizes.exec (h : T.Realizes D c m n t) : Achieves D c m t (T.Same n) :=
  h m (Same.refl T m)

theorem Realizes.le (h : T.Realizes D c m n t) (k : t ≤ u) : T.Realizes D c m n u :=
  fun x g => (h x g).le k

theorem Realizes.adjust (h : T.Realizes D c m n t) (p : T.Same n y) :
    T.Realizes D c m y t := fun x g => (h x g).imp (fun _ v => p.symm.trans v)

theorem Realizes.skip : T.Realizes D .skip m m 1 := fun _ h => Achieves.skip h

theorem Realizes.seq (h : T.Realizes D a m n t) (k : T.Realizes D b n x u) :
    T.Realizes D (.seq a b) m x (t+u+1) :=
  fun y g => (h y g).seq (fun _ v => k _ v)

theorem Realizes.branch (hi : i < D.words) (vi : T.visible i) (p : m i = 0 → T.Realizes D a m n t)
    (q : m i ≠ 0 → T.Realizes D b m n t) : T.Realizes D (.test i a b) m n (t+3) := by
  intro x h
  exact Achieves.branch hi (fun v => p ((h.on vi).symm.trans v) x h)
      (fun v => q (fun e => v ((h.on vi).trans e)) x h)

theorem Realizes.loop {states : Nat → Store} {f : Nat → Nat} (hi : i < D.words)
    (vi : T.visible i) (base : states 0 i = 0) (start : 3 ≤ f 0)
    (step : ∀ z < j, states (z+1) i ≠ 0 ∧ ∃ t, T.Realizes D c (states (z+1)) (states z) t ∧
      t + f z + 4 ≤ f (z+1)) :
    T.Realizes D (.loop i c) (states j) (states 0) (f j) := by
  intro x h
  apply Achieves.loop (Inv := fun z m => z ≤ j ∧ T.Same (states z) m)
    (T := f) (d := j) hi start _ _ ⟨Nat.le_refl _,h⟩
  · exact fun _ h => ⟨(h.2.on vi).trans base,h.2⟩
  · rintro z m ⟨hz,hm⟩
    obtain ⟨hp,t,ht,hc⟩ := step z hz
    exact ⟨fun v => hp ((hm.on vi).symm.trans v), t,hc,
      (ht m hm).imp (fun _ u => ⟨by omega,u⟩)⟩

def assign (T : Temp) (i : Nat) (e : Term) :=
  Code.seq (e.code T.lo) (.atom (.copy i T.lo))

def store (T : Temp) (a e : Term) :=
  Code.seq (a.code T.lo) (.seq (e.code (T.lo+1)) (.atom (.store T.lo (T.lo+1))))

theorem assign_ok {e : Term} (r : e.Ready D m T.lo T.hi)
    (st : T.span D e.height) (hi : i < D.words) :
    T.Realizes D (T.assign i e) m (Ram.set m i (e.val D.input m)) (e.charge+17) := by
  intro x hx
  obtain ⟨rx,ex⟩ := r.transfer hx
  apply Achieves.seq (Term.execute rx (Nat.le_refl _) st.1 st.2)
  rintro y ⟨ey,fy⟩
  have h : y T.lo = e.val D.input m := ey.trans ex
  have g := hx.trans (fy.expand (Nat.le_refl _) st.1)
  have ht := e.height_pos
  obtain ⟨s,u⟩ := st
  have ha : Instr.access D.words D.length y (.copy i T.lo) := ⟨hi, by omega⟩
  apply Achieves.atom ha
  · change (y T.lo).natAbs ≤ D.limit
    rw [h]; exact r.width
  · change T.Same _ (Ram.set y i (y T.lo))
    rw [h]
    exact g.set i _

theorem store_ok {a e : Term} (ra : a.Ready D m T.lo T.hi) (r : e.Ready D m T.lo T.hi)
    (st : T.span D (max a.height (e.height+1))) (v : SafeIndex D.words (a.val D.input m)) :
    T.Realizes D (T.store a e) m (Ram.set m (a.val D.input m).toNat (e.val D.input m))
      (a.charge+e.charge+18) := by
  intro x hx
  obtain ⟨s,u⟩ := st
  obtain ⟨ra',xa⟩ := ra.transfer hx
  rw [show a.charge+e.charge+18 = a.charge+(e.charge+16+1)+1 by omega]
  apply Achieves.seq (Term.execute ra' (Nat.le_refl _) (show T.lo+a.height ≤ T.hi by omega) u)
  rintro y ⟨ya,fy⟩
  have gy := hx.trans (fy.expand (Nat.le_refl _) (by omega))
  obtain ⟨re,ye⟩ := r.transfer gy
  apply Achieves.seq (Term.execute (p := T.lo+1) re (by omega) (by omega) u)
  rintro z ⟨ze,fz⟩
  have za : z T.lo = a.val D.input m := (fz T.lo (.inl (by omega))).trans (ya.trans xa)
  have gz := gy.trans (fz.expand (by omega) (by omega))
  have zv := ze.trans ye
  have hp := e.height_pos
  have ha : Instr.access D.words D.length z (.store T.lo (T.lo+1)) :=
    ⟨by omega,by omega,(by rw [za]; exact v)⟩
  apply Achieves.atom ha
  · change (z (T.lo+1)).natAbs ≤ D.limit
    rw [zv]; exact r.width
  · change T.Same _ (Ram.set z (z T.lo).toNat (z (T.lo+1)))
    rw [za,zv]
    exact gz.set _ _

def whenZero (T : Temp) (e : Term) (a b : Code) :=
  Code.seq (e.code T.lo) (.test T.lo a b)

theorem test_ok {e : Term} (r : e.Ready D m T.lo T.hi) (st : T.span D e.height)
    (p : e.val D.input m = 0 → T.Realizes D a m n t)
    (q : e.val D.input m ≠ 0 → T.Realizes D b m n t) :
    T.Realizes D (T.whenZero e a b) m n (e.charge+t+4) := by
  intro x hx
  obtain ⟨rx,ex⟩ := r.transfer hx
  rw [show e.charge+t+4 = e.charge+(t+3)+1 by omega]
  apply Achieves.seq (Term.execute rx (Nat.le_refl _) st.1 st.2)
  rintro y ⟨ey,fy⟩
  have h := ey.trans ex
  have g := hx.trans (fy.expand (Nat.le_refl _) st.1)
  have ht := e.height_pos
  obtain ⟨s,u⟩ := st
  exact Achieves.branch (by omega) (fun v => p (h.symm.trans v) y g)
    (fun v => q (fun e => v (h.trans e)) y g)

end Temp
end Word3.Ram
