import Word3.Machine

/-!
Compilation of fixed arithmetic trees to the shared short-word RAM. Only direct
registers are used. Execution writes its value to the first scratch register,
preserves all lower registers, and checks every actually executed temporary.
-/

namespace Word3.Zero.Low

open Word3.Ram

inductive Expr where
  | const (z : Int)
  | reg (i : Nat)
  | bin (op : Op) (x y : Expr)
  | test (i : Nat) (zero nonzero : Expr)

namespace Expr

def value (m : Store) : Expr → Int
  | .const z => z
  | .reg i => m i
  | .bin op x y => op.eval (value m x) (value m y)
  | .test i a b => if m i = 0 then value m a else value m b

def code (p : Nat) : Expr → Code
  | .const z => .atom (.const p z)
  | .reg i => .atom (.copy p i)
  | .bin op x y => .seq (code p x)
      (.seq (code (p+1) y) (.atom (.bin p op p (p+1))))
  | .test i a b => .test i (code p a) (code p b)

def height : Expr → Nat
  | .const _ | .reg _ => 1
  | .bin _ x y => max x.height (y.height + 1)
  | .test _ a b => max a.height b.height

def work : Expr → Nat
  | .const _ | .reg _ => 16
  | .bin _ x y => x.work + y.work + 18
  | .test _ a b => max a.work b.work + 3

def Safe (p w : Nat) (m : Store) : Expr → Prop
  | .const z => z.natAbs ≤ w
  | .reg i => i < p ∧ (m i).natAbs ≤ w
  | .bin op x y => Safe p w m x ∧ Safe p w m y ∧
      (op.eval (value m x) (value m y)).natAbs ≤ w
  | .test i a b => i < p ∧ (if m i = 0 then Safe p w m a else Safe p w m b)

variable {m n I : Store} {p q r s w : Nat} {e : Expr}

theorem height_pos (e : Expr) : 0 < e.height := by
  induction e <;> simp only [height] <;> omega

theorem Safe.move (h : Safe p w m e) (hp : p ≤ q) (hframe : ∀ i < p, n i = m i) :
    Safe q w n e ∧ e.value n = e.value m := by
  induction e with
  | const => exact ⟨h, rfl⟩
  | reg i =>
    obtain ⟨hi, hw⟩ := h
    exact ⟨⟨by omega, by rw [hframe _ hi]; exact hw⟩, hframe i hi⟩
  | bin op a b ia ib =>
    obtain ⟨ha, hb, hw⟩ := h
    obtain ⟨ha', hea⟩ := ia ha
    obtain ⟨hb', heb⟩ := ib hb
    simp only [Safe, value, hea, heb]
    exact ⟨⟨ha', hb', hw⟩, trivial⟩
  | test i a b ia ib =>
    obtain ⟨hi, hx⟩ := h
    simp only [Safe, value, hframe _ hi]
    by_cases hz : m i = 0
    · simp only [hz, ↓reduceIte] at hx ⊢
      exact ⟨⟨by omega, (ia hx).1⟩, (ia hx).2⟩
    · simp only [hz, ↓reduceIte] at hx ⊢
      exact ⟨⟨by omega, (ib hx).1⟩, (ib hx).2⟩

theorem Safe.width (he : Safe p w m e) : (e.value m).natAbs ≤ w := by
  induction e with
  | const => exact he
  | reg => exact he.2
  | bin => exact he.2.2
  | test i a b ia ib =>
    obtain ⟨_, hu⟩ := he
    simp only [value]
    split <;> rename_i h
    · simp only [h, ↓reduceIte] at hu
      exact ia hu
    · simp only [h, ↓reduceIte] at hu
      exact ib hu

theorem execute (he : Safe p w m e) (hs : p + e.height ≤ s) :
    ∃ n t, Run I r s w (e.code p) m n t ∧ t ≤ e.work ∧ n p = e.value m ∧
      ∀ i < p, n i = m i := by
  induction e generalizing p m with
  | const z =>
    have ha : Instr.access s r m (.const p z) := by
      simp only [height] at hs
      exact hs
    exact ⟨_, 16, .atom ha he, Nat.le_refl _, set_same _ _ _,
      fun _ hi => set_ne _ _ (Nat.ne_of_lt hi)⟩
  | reg i =>
    obtain ⟨hi, hw⟩ := he
    simp only [height] at hs
    have ha : Instr.access s r m (.copy p i) := ⟨by omega, by omega⟩
    exact ⟨_, 16, .atom ha hw, Nat.le_refl _, set_same _ _ _,
      fun _ hj => set_ne _ _ (Nat.ne_of_lt hj)⟩
  | bin op a b ia ib =>
    obtain ⟨ha, hb, hw⟩ := he
    simp only [height] at hs
    obtain ⟨x, t, hrun, ht, hx, hframe⟩ := ia ha (by omega)
    obtain ⟨hb', hbx⟩ := hb.move (Nat.le_succ p) hframe
    obtain ⟨y, u, hrun', hu, hy, hframe'⟩ := ib hb' (by omega)
    have hy' : y p = a.value m := (hframe' p (by omega)).trans hx
    have huz := b.height_pos
    have haddr : Instr.access s r y (.bin p op p (p+1)) := ⟨by omega, by omega, by omega⟩
    have hword : (Instr.value I y (.bin p op p (p+1))).natAbs ≤ w := by
      simp only [Instr.value, hy', hy, hbx]
      exact hw
    refine ⟨_, _, .seq hrun (.seq hrun' (.atom haddr hword)), ?_, ?_, ?_⟩
    · simp only [work]; omega
    · simp only [Instr.step, Instr.dest, Instr.value, set_same, value, hy', hy, hbx]
    · intro i hi
      simp only [Instr.step, Instr.dest, set_ne _ _ (Nat.ne_of_lt hi)]
      exact (hframe' i (by omega)).trans (hframe i hi)
  | test i a b ia ib =>
    obtain ⟨hi, hx⟩ := he
    simp only [height] at hs
    by_cases hz : m i = 0
    · simp only [hz, ↓reduceIte] at hx
      obtain ⟨x, t, hrun, ht, hv, hf⟩ := ia hx (by omega)
      refine ⟨x, t+3, .test (by omega) ?_, ?_, ?_, hf⟩
      · simpa only [hz, ↓reduceIte] using hrun
      · simp only [work]; omega
      · simpa only [value, hz, ↓reduceIte] using hv
    · simp only [hz, ↓reduceIte] at hx
      obtain ⟨x, t, hrun, ht, hv, hf⟩ := ib hx (by omega)
      refine ⟨x, t+3, .test (by omega) ?_, ?_, ?_, hf⟩
      · simpa only [hz, ↓reduceIte] using hrun
      · simp only [work]; omega
      · simpa only [value, hz, ↓reduceIte] using hv

def assign (p dest : Nat) (e : Expr) : Code :=
  .seq (e.code p) (.atom (.copy dest p))

theorem write {dest : Nat} (he : Safe p w m e) (hs : p + e.height ≤ s) (hd : dest < p) :
    ∃ n t, Run I r s w (e.assign p dest) m n t ∧ t ≤ e.work + 17 ∧
      n dest = e.value m ∧ ∀ i < p, i ≠ dest → n i = m i := by
  obtain ⟨x, t, hr, ht, hv, hf⟩ := execute (I := I) (r := r) he hs
  have hh := e.height_pos
  have ha : Instr.access s r x (.copy dest p) := ⟨by omega, by omega⟩
  have hw : (x p).natAbs ≤ w := by
    rw [hv]
    exact he.width
  refine ⟨_, _, .seq hr (.atom ha hw), by omega, ?_, ?_⟩
  · exact (set_same _ _ _).trans hv
  · intro i hi hne
    exact (set_ne _ _ hne).trans (hf i hi)

end Expr

end Word3.Zero.Low
