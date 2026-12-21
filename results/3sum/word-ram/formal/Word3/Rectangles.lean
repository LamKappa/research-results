import Word3.Six

/-! Bilinear formulas with independent row, output and column types.
Packing the three types in a sum for a tensor comparison does not force
an implementation to pad the actual input arrays. -/
noncomputable section
namespace Word3.Table
open Format Decomposition
open scoped Classical

variable {F A C B : Type} [Field F] {w : Size} {k r : ℕ}

structure Factors (F A C B : Type) (w : Size) where
  left : A → Fin w.ac → Fin w.ab → Fin w.a → F
  out : C → Fin w.ac → Fin w.cb → Fin w.c → F
  right : B → Fin w.ab → Fin w.cb → Fin w.b → F
  coeff : Index w → F

def Factors.entry (T : Factors F A C B w) (a : A) (c : C) (b : B) : F :=
  ∑ i : Index w, T.left a (AC i) (AB i) (AA i) *
    T.out c (AC i) (CB i) (CC i) * T.right b (AB i) (CB i) (BB i) * T.coeff i

abbrev Joint (A C B : Type) := A ⊕ C ⊕ B

def join (a : A) (c : C) (b : B) : Fin 3 → Joint A C B :=
  ![Sum.inl a, Sum.inr (Sum.inl c), Sum.inr (Sum.inr b)]

def Factors.merge (T : Factors F A C B w) : Four F (Joint A C B) w where
  left := Sum.elim T.left (fun _ => 0)
  out := Sum.elim (fun _ => 0) (Sum.elim T.out (fun _ => 0))
  right := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) T.right)
  coeff := T.coeff

theorem Factors.merge_entry (T : Factors F A C B w) (a : A) (c : C) (b : B) :
    T.merge.value (join a c b) = T.entry a c b := rfl

def lift (t : A → C → B → F) (a : Fin k → A) (c : Fin k → C) (b : Fin k → B) :=
  ∏ i, t (a i) (c i) (b i)

structure Linear (F A C B : Type) (k r : ℕ) where
  left : Fin r → (Fin k → A) → F
  out : Fin r → (Fin k → C) → F
  right : Fin r → (Fin k → B) → F

def Linear.Represents (D : Linear F A C B k r) (t : A → C → B → F) :=
  ∀ a c b, lift t a c b = ∑ i, D.left i a * D.out i c * D.right i b

theorem split {T : Factors F A C B w} (h : Formula T.merge.value k r) :
    ∃ D : Linear F A C B k r, D.Represents T.entry := by
  obtain ⟨m, h⟩ := h
  let D : Linear F A C B k r :=
    ⟨fun i a => m 0 (fun t => .inl (a t)) i,
     fun i c => m 1 (fun t => .inr (.inl (c t))) i,
     fun i b => m 2 (fun t => .inr (.inr (b t))) i⟩
  refine ⟨D,fun a c b => ?_⟩
  let x : Fin 3 → Fin k → Joint A C B := fun j t => join (a t) (c t) (b t) j
  change block T.merge.value k x = _
  rw [h]
  exact Finset.sum_congr rfl (fun i _ => by rw [Fin.prod_univ_three]; rfl)

variable [Fintype A] [Fintype B]

def Linear.evaluate (D : Linear F A C B k r) (x : (Fin k → A) → F) (y : (Fin k → B) → F)
    (c : Fin k → C) :=
  ∑ i, (∑ a, D.left i a * x a) * (∑ b, D.right i b * y b) * D.out i c

theorem Linear.correct {D : Linear F A C B k r} {t : A → C → B → F}
    (h : D.Represents t) (x : (Fin k → A) → F) (y : (Fin k → B) → F) (c : Fin k → C) :
    D.evaluate x y c = ∑ a, ∑ b, lift t a c b * x a * y b := by
  unfold evaluate
  unfold Represents at h
  simp only [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i _
  ring

end Word3.Table
