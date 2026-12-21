import Word3.RankRam

/-!
A small register compiler for the finite-field preparation. An expression
has an explicit program-producing function and a proof for every valid input.
All exponents are fixed before the input. The size parameter of a context
is at least two, usually p raised to the extension degree.
-/

namespace Word3.Rank.Scalar
open Word3.Ram

structure Context (A : Type) where
  size : A → ℕ
  two : ∀ x, 2 ≤ size x
  lo : ℕ
  ready : A → Store → Prop
  move : ∀ {x m n}, ready x m → (∀ i < lo, n i = m i) → ready x n

def Preserved (a : ℕ) (m u : Store) : Prop := ∀ i < a, u i = m i

variable {A T : Type} {C : Context A} {a b i j s r w : ℕ} {m u v : Store}

theorem Preserved.trans (h : Preserved a m u) (h' : Preserved a u v) :
    Preserved a m v := fun k h₀ => (h' k h₀).trans (h k h₀)

theorem Preserved.down (h : Preserved b m u) (ha : a ≤ b) : Preserved a m u :=
  fun k hk => h k (lt_of_lt_of_le hk ha)

theorem Preserved.write (m : Store) (ha : a ≤ b) (z : ℤ) : Preserved a m (set m b z) :=
  fun k hk => set_ne _ _ (by omega)

theorem Context.after {x : A} (h : C.ready x m) (ha : C.lo ≤ a) (he : Preserved a m u) :
    C.ready x u := C.move h (he.down ha)

theorem power_mono {B : ℕ} (hB : 2 ≤ B) (h : i ≤ j) : B^i ≤ B^j :=
  Nat.pow_le_pow_right (by omega) h

theorem power_one {B : ℕ} (hB : 2 ≤ B) (i : ℕ) : 1 ≤ B^i :=
  Nat.one_le_pow _ _ (by omega)

theorem power_256 {B : ℕ} (hB : 2 ≤ B) : 256 ≤ B^8 :=
  Nat.pow_le_pow_left hB 8

theorem overhead {B : ℕ} (hB : 2 ≤ B) (j : ℕ) :
    B^j + B^j + 128 ≤ B^(j+8) := by
  rw [pow_add]
  have h := power_one hB j
  have h' := Nat.mul_le_mul_left (B^j) (power_256 hB)
  omega

structure Compiled (C : Context A) (f : A → ℕ) (a : ℕ) where
  code : Code
  span : ℕ
  exp : ℕ
  run : ∀ (x : A) (m I : Store) (r s w : ℕ), C.ready x m →
    a + span ≤ s → C.size x ^ exp ≤ w →
    ∃ out t, Run I r s w code m out t ∧ t ≤ C.size x ^ exp ∧
      Preserved a m out ∧ out a = (f x : ℤ)

structure Calc (C : Context A) (f : A → ℕ) where
  word : ℕ
  bound : ∀ x, f x ≤ C.size x ^ word
  build : ∀ a, C.lo ≤ a → Compiled C f a

namespace Calc
variable {f g : A → ℕ}

def congr (c : Calc C f) (h : ∀ x, f x = g x) : Calc C g :=
  (funext h : f = g) ▸ c

def pull (c : Calc C f) {D : Context T} (π : T → A)
    (hs : ∀ y, D.size y = C.size (π y)) (hl : C.lo ≤ D.lo)
    (hm : ∀ y m, D.ready y m → C.ready (π y) m) :
    Calc D (fun y => f (π y)) where
  word := c.word
  bound y := by rw [hs];exact c.bound _
  build a ha :=
    let t := c.build a (hl.trans ha)
    {code := t.code
     span := t.span
     exp := t.exp
     run := fun y m I r s w h H W => by
       rw [hs] at W ⊢
       exact t.run _ m I r s w (hm y m h) H W}

def const (C : Context A) (k : ℕ) : Calc C (fun _ => k) where
  word := k
  bound x := (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (C.two x) _)
  build a _ :=
    {code := .atom (.const a k)
     span := 1
     exp := k+8
     run := fun x m I r s w _ hs hw => by
       have hB := C.two x
       have hk : k ≤ C.size x ^ k := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hB _)
       have ht := overhead hB k
       refine ⟨set m a k,16,?_,by omega,Preserved.write _ le_rfl _,set_same _ _ _⟩
       exact DotRam.atom_value (i := .const a k) (z := ↑k)
         (by simp [Instr.access];omega) rfl (by rw [Int.natAbs_natCast];omega)}

def reg (C : Context A) (j e : ℕ) (hj : j < C.lo)
    (get : ∀ x m, C.ready x m → m j = ↑(f x)) (hbound : ∀ x, f x ≤ C.size x ^ e) :
    Calc C f where
  word := e
  bound := hbound
  build a ha :=
    {code := .atom (.copy a j)
     span := 1
     exp := e+8
     run := fun x m I r s w hm hs hw => by
       have ht := overhead (C.two x) e
       have h := hbound x
       refine ⟨set m a (f x),16,?_,by omega,Preserved.write _ le_rfl _,set_same _ _ _⟩
       exact DotRam.atom_value (i := .copy a j) (z := ↑(f x))
         (by simp [Instr.access];omega) (get x m hm) (by rw [Int.natAbs_natCast];omega)}

def bin (u : Calc C f) (v : Calc C g) (op : Op) {z : A → ℕ}
    (he : ∀ x, op.eval (f x) (g x) = ↑(z x))
    (hz : ∀ x, z x ≤ (f x + 1)*(g x + 1)) : Calc C z :=
  let e := (u.word+1)+(v.word+1)
  have hb : ∀ x, z x ≤ C.size x ^ e := by
    intro x
    have two := C.two x
    have plus (y j : ℕ) (h : y ≤ C.size x ^ j) : y+1 ≤ C.size x ^ (j+1) := by
      have h₁ := power_one two j
      have h₂ := Nat.mul_le_mul_left (C.size x ^ j) two
      rw [pow_succ]
      omega
    unfold e
    rw [pow_add]
    exact (hz x).trans (Nat.mul_le_mul (plus _ _ (u.bound x)) (plus _ _ (v.bound x)))
  {word := e
   bound := hb
   build := fun a ha =>
    let U := u.build a ha
    let V := v.build (a+1) (by omega)
    let m := max e (max U.exp V.exp)
    {code := .seq U.code (.seq V.code (.atom (.bin a op a (a+1))))
     span := U.span + V.span + 2
     exp := m+8
     run := fun x st I r s w rst hs hw => by
       have hB := C.two x
       have hot := overhead hB m
       have hU := power_mono hB (show U.exp ≤ m by unfold m;omega)
       have hV := power_mono hB (show V.exp ≤ m by unfold m;omega)
       have hZ := (hb x).trans (power_mono hB (show e ≤ m by unfold m;omega))
       obtain ⟨st₁,t₁,r₁,c₁,p₁,g₁⟩ := U.run x st I r s w rst (by omega) (by omega)
       obtain ⟨st₂,t₂,r₂,c₂,p₂,g₂⟩ := V.run x st₁ I r s w (C.after rst ha p₁) (by omega) (by omega)
       have hval : (Instr.bin a op a (a+1)).value I st₂ = ↑(z x) := by
         rw [Instr.value,g₂,p₂ a (by omega),g₁,he]
       have r₃ : Run I r s w (.atom (.bin a op a (a+1))) st₂ (set st₂ a (z x)) 16 :=
         DotRam.atom_value (by simp [Instr.access];omega) hval (by rw [Int.natAbs_natCast];omega)
       exact ⟨_,_,.seq r₁ (.seq r₂ r₃),by omega,
         (p₁.trans (p₂.down (by omega))).trans (Preserved.write _ le_rfl _),set_same _ _ _⟩}}

end Calc
end Word3.Rank.Scalar
