import Word3.Machine

/-! An upper-bound calculus for actual executions. Assertions may
describe an arbitrary initial store. They are used only by proofs. -/
namespace Word3.Ram

structure Device where
  input : Store
  length : Nat
  words : Nat
  limit : Nat

def Achieves (D : Device) (c : Code) (m : Store) (T : Nat) (P : Store → Prop) : Prop :=
  ∃ n t, Run D.input D.length D.words D.limit c m n t ∧ t ≤ T ∧ P n

def SafeIndex (d : Nat) (v : Int) : Prop := 0 ≤ v ∧ v.toNat < d

def Keep (m n : Store) (lo hi : Nat) := ∀ i, i < lo ∨ hi ≤ i → n i = m i

variable {D : Device} {m n x y : Store} {c a b : Code} {i j lo hi t u : Nat} {P Q : Store → Prop}

theorem Keep.refl (m : Store) (lo hi : Nat) : Keep m m lo hi := fun _ _ => rfl

theorem Keep.trans (h : Keep m n lo hi) (k : Keep n x lo hi) : Keep m x lo hi :=
  fun i g => (k i g).trans (h i g)

theorem Keep.expand {l r : Nat} (h : Keep m n lo hi) (hl : l ≤ lo) (hr : hi ≤ r) :
    Keep m n l r := fun i g => h i (by omega)

theorem Keep.store (m : Store) (v : Int) (hl : lo ≤ i) (hr : i < hi) :
    Keep m (set m i v) lo hi := fun _ h => set_ne _ _ (by omega)

theorem Achieves.imp (h : Achieves D c m t P) (k : ∀ n, P n → Q n) :
    Achieves D c m t Q := by
  obtain ⟨n,p,r,hp,v⟩ := h
  exact ⟨n,p,r,hp,k _ v⟩

theorem Achieves.le (h : Achieves D c m t P) (k : t ≤ u) : Achieves D c m u P := by
  obtain ⟨n,p,r,hp,v⟩ := h
  exact ⟨n,p,r,Nat.le_trans hp k,v⟩

theorem Achieves.seq (h : Achieves D a m t P)
    (k : ∀ n, P n → Achieves D b n u Q) : Achieves D (.seq a b) m (t+u+1) Q := by
  obtain ⟨n,p,r,hp,v⟩ := h
  obtain ⟨x,q,s,hq,w⟩ := k n v
  exact ⟨x,p+q+1,.seq r s,by omega,w⟩

theorem Achieves.skip (h : P m) : Achieves D .skip m 1 P := ⟨_,_,.skip,Nat.le_refl _,h⟩

theorem Achieves.atom {a : Instr} (ha : a.access D.words D.length m)
    (hv : (a.value D.input m).natAbs ≤ D.limit) (h : P (a.step D.input m)) :
    Achieves D (.atom a) m 16 P := ⟨_,_,.atom ha hv,Nat.le_refl _,h⟩

theorem Achieves.branch (hi : i < D.words)
    (yes : m i = 0 → Achieves D a m t P) (no : m i ≠ 0 → Achieves D b m t P) :
    Achieves D (.test i a b) m (t+3) P := by
  have h : Achieves D (if m i = 0 then a else b) m t P := by
    split
    · exact yes (by assumption)
    · exact no (by assumption)
  obtain ⟨n,v,p,q,z⟩ := h
  exact ⟨n,v+3,.test hi p,by omega,z⟩

/-- The variant d and the invariant are ghost indices for induction.
The loop itself tests precisely one stored word. The potential T allows
different amounts of work to be performed at successive visits. -/
theorem Achieves.loop {Inv : Nat → Store → Prop} {T : Nat → Nat}
    (hi : i < D.words) (h0 : 3 ≤ T 0)
    (exit : ∀ n, Inv 0 n → n i = 0 ∧ P n)
    (step : ∀ d n, Inv (d+1) n → n i ≠ 0 ∧
      ∃ v, v + T d + 4 ≤ T (d+1) ∧ Achieves D a n v (Inv d)) {d : Nat} (h : Inv d m) :
    Achieves D (.loop i a) m (T d) P := by
  induction d generalizing m with
  | zero => exact ⟨_,_,.stop hi (exit _ h).1,h0,(exit _ h).2⟩
  | succ d ih =>
    obtain ⟨more,v,hv,x,hx,rx,bx,px⟩ := step d m h
    obtain ⟨y,hy,ry,by',py⟩ := ih px
    exact ⟨_,_,.next hi more rx ry,by omega,py⟩

theorem Achieves.repeat {Inv : Nat → Store → Prop}
    (hi : i < D.words) (exit : ∀ n, Inv 0 n → n i = 0 ∧ P n)
    (step : ∀ d n, Inv (d+1) n → n i ≠ 0 ∧ Achieves D a n t (Inv d)) {d : Nat} (h : Inv d m) :
    Achieves D (.loop i a) m (3+(t+4)*d) P := by
  apply Achieves.loop (T := fun i => 3+(t+4)*i) hi (by omega) exit _ h
  intro k n hn
  exact ⟨(step k n hn).1,t,by rw [Nat.mul_succ]; omega,(step k n hn).2⟩

end Word3.Ram
