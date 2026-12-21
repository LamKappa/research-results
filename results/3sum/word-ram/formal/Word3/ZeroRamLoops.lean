import Word3.Machine

/-!
A fixed nesting of countdown loops visits every candidate tuple in [0,B]^K.
B and one occupy the two registers at base. The two outputs are at out and
out+1. Roots start at out+2. The body preserves the roots and the input prefix.
The context, including a target tuple used for the proof, never occurs in code.
-/

namespace Word3.Zero.Low

open Word3.Ram

def counter (out k : Nat) := out+2+k

def cycleBody (base out k : Nat) (inner : Code) : Code :=
  .seq inner (.atom (.bin (counter out k) .sub (counter out k) (base+1)))

def wrap (base out k : Nat) (inner : Code) : Code :=
  .seq (.atom (.copy (counter out k) base))
    (.seq (.loop (counter out k) (cycleBody base out k inner)) inner)

def enumerate (base out : Nat) (body : Code) : Nat → Nat → Code
  | _, 0 => body
  | k, d+1 => wrap base out k (enumerate base out body (k+1) d)

structure Context (base out : Nat) where
  B : Nat
  init : Store
  target : Nat → Nat
  left : Int
  right : Int
  below : base+1 < out
  bound : init base = (B : Int)
  one : init (base+1) = 1
  targetBound : ∀ i, target i ≤ B

namespace Context

variable {base out : Nat} (C : Context base out)

def Fixed (m : Store) : Prop := ∀ i < out, m i = C.init i

def Valid (k : Nat) (m : Store) : Prop :=
  ∀ i < k, ∃ a : Nat, a ≤ C.B ∧ m (counter out i) = (a : Int)

def Hit (k : Nat) (m : Store) : Prop :=
  ∀ i < k, m (counter out i) = (C.target i : Int)

def Good (m : Store) : Prop := m out = C.left ∧ m (out+1) = C.right

def Same (out k : Nat) (m n : Store) : Prop :=
  ∀ i < k, n (counter out i) = m (counter out i)

def Stage (I : Store) (r s w k : Nat) (program : Code) (price : Nat) : Prop :=
  ∀ m, C.Fixed m → C.Valid k m →
    ∃ n t, Run I r s w program m n t ∧ t ≤ price ∧ C.Fixed n ∧ Same out k m n ∧
      (C.Good m ∨ C.Hit k m → C.Good n)

variable {C} {I m n z : Store} {r s w k a price : Nat} {inner : Code}

theorem Valid.move (hv : C.Valid k m) (he : Same out k m n) : C.Valid k n := by
  intro i hi
  rw [he i hi]
  exact hv i hi

theorem Hit.move (hv : C.Hit k m) (he : Same out k m n) : C.Hit k n := by
  intro i hi
  exact (he i hi).trans (hv i hi)

theorem Same.trans (h : Same out k m n) (g : Same out k n z) : Same out k m z :=
  fun i hi => (g i hi).trans (h i hi)

theorem Same.weaken (h : Same out (k+1) m n) : Same out k m n :=
  fun i hi => h _ (by omega)

theorem Same.update (m : Store) (out k : Nat) (x : Int) :
    Same out k m (set m (counter out k) x) := by
  intro i hi
  exact set_ne _ _ (by unfold counter; omega)

theorem Fixed.update (h : C.Fixed m) (k : Nat) (x : Int) :
    C.Fixed (set m (counter out k) x) := by
  intro i hi
  exact (set_ne _ _ (by unfold counter; omega)).trans (h i hi)

theorem Good.update (h : C.Good m) (k : Nat) (x : Int) :
    C.Good (set m (counter out k) x) := by
  constructor
  · exact (set_ne _ _ (by unfold counter; omega)).trans h.1
  · exact (set_ne _ _ (by unfold counter; omega)).trans h.2

theorem Valid.step (h : C.Valid k m) (ha : a ≤ C.B)
    (ht : m (counter out k) = (a : Int)) : C.Valid (k+1) m := by
  intro i hi
  by_cases he : i = k
  · subst i; exact ⟨_, ha, ht⟩
  · exact h i (by omega)

theorem Hit.step (h : C.Hit k m)
    (ht : m (counter out k) = (C.target k : Int)) : C.Hit (k+1) m := by
  intro i hi
  by_cases he : i = k
  · subst i; exact ht
  · exact h i (by omega)

theorem cycleRun (hinner : C.Stage I r s w (k+1) inner price)
    (hs : counter out k < s) (hw : C.B ≤ w) (ha : a ≤ C.B)
    (hf : C.Fixed m) (hv : C.Valid k m) (ht : m (counter out k) = (a : Int)) :
    ∃ n t, Run I r s w (.loop (counter out k) (cycleBody base out k inner)) m n t ∧
      t ≤ a*(price+21)+3 ∧ C.Fixed n ∧ Same out k m n ∧ n (counter out k) = 0 ∧
      (C.Good m ∨ (C.Hit k m ∧ 0 < C.target k ∧ C.target k ≤ a) → C.Good n) := by
  induction a generalizing m with
  | zero =>
    exact ⟨m, 3, .stop hs ht, by omega, hf, fun _ _ => rfl, ht, by
      rintro (hg | ⟨_, hpos, hle⟩)
      · exact hg
      · omega⟩
  | succ a ih =>
    obtain ⟨x, t, hr, hprice, hx, he, hgood⟩ := hinner m hf (hv.step ha ht)
    have hxt := (he k (by omega)).trans ht
    have hxo := (hx (base+1) C.below).trans C.one
    have hb := C.below
    let dec := Instr.bin (counter out k) .sub (counter out k) (base+1)
    have haddr : Instr.access s r x dec := by
      unfold counter at *
      exact ⟨hs, hs, by omega⟩
    have hval : Instr.value I x dec = (a : Int) := by
      simp only [dec, Instr.value, Op.eval, hxt, hxo]
      omega
    have hword : (Instr.value I x dec).natAbs ≤ w := by rw [hval, Int.natAbs_natCast]; omega
    let y := set x (counter out k) (a : Int)
    have hdec : Run I r s w (.atom dec) x y 16 := by
      have hu : dec.step I x = y := by rw [Instr.step, hval]; rfl
      rw [← hu]; exact .atom haddr hword
    have hey : Same out k m y := he.weaken.trans (Same.update _ _ _ _)
    obtain ⟨z, u, hz, hu, hzf, hze, hzt, hzg⟩ :=
      ih (m := y) (by omega) (hx.update _ _) (hv.move hey) (set_same _ _ _)
    refine ⟨z, _, .next hs (by omega) (.seq hr hdec) hz, ?_, hzf, hey.trans hze, hzt, ?_⟩
    · rw [Nat.succ_mul]; omega
    · intro h
      apply hzg
      rcases h with hg | ⟨hm, hp, hl⟩
      · exact .inl ((hgood (.inl hg)).update _ _)
      · by_cases hh : C.target k = a+1
        · have ht' : C.Hit (k+1) m := hm.step (by rw [hh]; exact ht)
          exact .inl ((hgood (.inr ht')).update _ _)
        · exact .inr ⟨hm.move hey, hp, by omega⟩

theorem wrapStage (hinner : C.Stage I r s w (k+1) inner price)
    (hs : counter out k < s) (hw : C.B ≤ w) :
    C.Stage I r s w k (wrap base out k inner) ((C.B+1)*(price+21)) := by
  intro m hf hv
  have hb := C.below
  have hbound := (hf base (by omega)).trans C.bound
  let init := Instr.copy (counter out k) base
  let y := set m (counter out k) (C.B : Int)
  have haddr : Instr.access s r m init := ⟨hs, by unfold counter at hs; omega⟩
  have hval : Instr.value I m init = (C.B : Int) := hbound
  have hu : init.step I m = y := by rw [Instr.step, hval]; rfl
  have hstart : Run I r s w (.atom init) m y 16 := by
    rw [← hu]
    exact .atom haddr (by rw [hval, Int.natAbs_natCast]; exact hw)
  have hey : Same out k m y := Same.update _ _ _ _
  obtain ⟨z, u, hz, hu', hzf, hze, hzt, hzg⟩ :=
    cycleRun hinner hs hw (a := C.B) (m := y) (Nat.le_refl _) (hf.update _ _)
      (hv.move hey) (set_same _ _ _)
  have hez := hey.trans hze
  obtain ⟨x, t, hr, ht, hxf, hxe, hxg⟩ :=
    hinner z hzf ((hv.move hez).step (Nat.zero_le _) hzt)
  refine ⟨x, _, .seq hstart (.seq hz hr), ?_, hxf, hez.trans hxe.weaken, ?_⟩
  · rw [Nat.succ_mul]; omega
  · intro h
    apply hxg
    rcases h with hg | hm
    · exact .inl (hzg (.inl (hg.update _ _)))
    · by_cases hh : C.target k = 0
      · exact .inr ((hm.move hez).step (by rw [hh]; exact hzt))
      · exact .inl (hzg (.inr ⟨hm.move hey, by omega, C.targetBound k⟩))

theorem enumerateStage {d : Nat} (hbody : C.Stage I r s w (k+d) inner price)
    (hs : counter out (k+d) ≤ s) (hw : C.B ≤ w) :
    C.Stage I r s w k (enumerate base out inner k d)
      ((C.B+1)^d * (price+21*d)) := by
  induction d generalizing k with
  | zero => simpa [enumerate]
  | succ d ih =>
    rw [show k + d.succ = k+1+d by omega] at hbody hs
    have hi := ih (k := k+1) hbody hs
    have hw' := wrapStage hi (by unfold counter at *; omega) hw
    intro m hf hv
    obtain ⟨n, t, hr, ht, hnf, hne, hng⟩ := hw' m hf hv
    refine ⟨n, t, hr, Nat.le_trans ht ?_, hnf, hne, hng⟩
    rw [Nat.pow_succ', Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have hp : 1 ≤ (C.B+1)^d := Nat.one_le_pow _ _ (by omega)
    rw [show price + 21*d.succ = (price+21*d) + 21 by omega, Nat.mul_add _ (price+21*d) 21]
    omega

end Context
end Word3.Zero.Low
