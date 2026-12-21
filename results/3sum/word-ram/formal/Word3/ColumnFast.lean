import Word3.ColumnSelect
import Word3.Series

/-!
Compile variable-ordinal monomial generation into the finite RAM code
of the scalar compiler. Degree and channel are selected from a fixed
branch table. All source digits are computed by short-word operations.
-/
set_option autoImplicit false
namespace Word3.Columns
open Word3.Ram Word3.Zero

variable {X : Type} {C : Context X} {f : ℤ → Fin 6 → ℤ}
    {b : ℕ} {D val q z : X → ℕ} {w : X → Channel → ℤ}

private theorem static_signed {A : Type} [Fintype A] [DecidableEq A] {t : X → A}
    (h : Static C t) {F : A → X → ℤ} (k : ∀ a, Fast C (F a)) :
    Fast C (fun x => F (t x) x) := by
  classical
  have part (us : List A) : Fast C (fun x => if t x ∈ us then F (t x) x else 0) := by
    induction us with
    | nil => simpa using Fast.const C 0
    | cons a us ih =>
      apply (Fast.ite (h.test (fun i => i=a)) (k a) ih).change
      intro x
      by_cases e : t x = a <;> simp [e]
  simpa using part Finset.univ.toList

def Callable (C : Context X) (f : ℤ → Fin 6 → ℤ) : Prop :=
  ∀ (u : X → ℤ), Fast C u → ∀ k, Fast C (fun x => f (u x) k)

theorem callable_x (C : Context X) : Callable C xTerm := by
  intro u hu k
  fin_cases k <;> first | exact hu.mul hu | exact hu | exact Fast.const C 1

theorem callable_y (C : Context X) : Callable C yTerm := by
  intro u hu k
  fin_cases k <;> first | exact hu.mul hu | exact hu | exact Fast.const C 1

theorem atom_fast (hf : Callable C f) (hb : 0 < b) (hd : Width C D)
    (hp : ∀ x, 0 < D x) (hv : NatFast C val) (hq : NatFast C q) :
    Fast C (fun x => atomValue f b (val x) (D x) (q x)) := by
  let i := fun x => q x/6%D x
  let k := fun x => (⟨q x%6, Nat.mod_lt _ (by decide)⟩ : Fin 6)
  have hi : NatFast C i := (hq.div (NatFast.const C 6)).mod hd.read hp
  have hl : LogCount C.n i := hd.short.of_le (fun x => (Nat.mod_lt _ (hp x)).le)
  have he : Static C k :=
    Static.decode Fin.val Fin.val_injective (hq.mod (NatFast.const C 6) (fun _ => by decide))
  have hr := hv.fixedDigit hi hl b hb
  exact static_signed he (F := fun j x => f (↑(Carry.digit b (val x) (i x))) j) (hf _ hr)

theorem coeff_fast (hf : Callable C f) (hb : 0 < b) (hd : Width C D)
    (hp : ∀ x, 0 < D x) (hv : NatFast C val) (hz : NatFast C z) (j : ℕ) :
    Fast C (fun x => coeff f b (val x) (D x) j (z x)) := by
  induction j generalizing z with
  | zero => exact Fast.const C 1
  | succ j ih =>
    have hr := (hd.left 6).read.pow j
    have hq := hz.div hr
    have hk := hz.mod hr (fun x => Nat.pow_pos (Nat.mul_pos (by decide) (hp x)))
    exact (atom_fast hf hb hd hp hv hq).mul (ih hk)

theorem select_fast (hf : Callable C f) (hb : 0 < b) (hd : Width C D)
    (hp : ∀ x, 0 < D x) (hv : NatFast C val) (hz : NatFast C z)
    (hw : ∀ k, Fast C (fun x => w x k)) (xs : List (Channel × ℕ)) :
    Fast C (fun x => select f b (val x) (D x) (w x) xs (z x)) := by
  induction xs generalizing z with
  | nil => exact Fast.const C 0
  | cons u xs ih =>
    obtain ⟨k,j⟩ := u
    have hr := (hd.left 6).read.pow j
    exact Fast.ite (P:=fun x => z x < (6*D x)^j) (hz.lt hr)
      ((hw k).mul (coeff_fast hf hb hd hp hv hz j)) (ih (hz.sub hr))

theorem shifted_fast {a : X → ℤ} {off : X → ℕ} (ha : Fast C a)
    (ho : NatFast C off) (he : ∀ x, (a x).natAbs ≤ off x) :
    NatFast C (fun x => Carry.shifted (off x) (a x)) :=
  (ha.add ho).change (fun x => (Carry.shifted_eq (he x)).symm)

theorem item_fast (hf : Callable C f) (hb : 0 < b) (hd : Width C D)
    {a : X → ℤ} {off : X → ℕ} (hv : NatFast C (fun x => Carry.shifted (off x) (a x)))
    (hz : NatFast C z) (hw : ∀ k, Fast C (fun x => w x k)) {K : ℕ}
    (ht : ∀ x, z x < (schedule (D x+1) K).length) :
    Fast C (fun x => item f b (off x) (a x) (w x) ((schedule (D x+1) K)[z x]'(ht x))) := by
  have h := hd.add (Width.const C 1)
  exact (select_fast hf hb h (fun _ => Nat.succ_pos _) hv hz hw (scanOrder K)).change
    (fun x => select_eq _ _ _ _ _ _ (ht x))

end Word3.Columns
