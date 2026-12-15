module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
A finite linear dataflow language. Every wire index belongs to a finite type.
A row is generated as k indexed reads and known scalar gates, followed by
a chain of k binary additions from zero. A subtraction can instead use
the scalar representing -1. A frozen subcircuit runs once in the field
and is charged to the size before the dependent rows are generated.
-/
namespace Evidence.Fast

/-- The concrete finite addresses used by rows and banks of copies. -/
class Bank (I : Type) where
  width : ℕ
  index : I ≃ Fin width

instance {n : ℕ} : Bank (Fin n) := ⟨n,Equiv.refl _⟩
instance {n : ℕ} [NeZero n] : Bank (ZMod n) := ⟨n,
  ⟨fun x => ⟨x.val, x.val_lt⟩, fun i => (i.val:ZMod n),
    fun x => ZMod.natCast_zmod_val x,
    fun i => Fin.ext ((ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt i.isLt))⟩⟩
instance {I J : Type} [a : Bank I] [b : Bank J] : Bank (I × J) :=
  ⟨a.width*b.width, (Equiv.prodCongr a.index b.index).trans finProdFinEquiv⟩

theorem Bank.width_eq {I : Type} [Fintype I] [a : Bank I] : a.width = Fintype.card I := by
  rw [Fintype.card_congr a.index,Fintype.card_fin]

/-- Materialize every coordinate once, then read by its short address.
For products the forward map is row-major and the inverse is div/mod. -/
def bank {I T : Type} [a : Bank I] (f : I → T) : I → T :=
  let cells := Array.ofFn (fun i => f (a.index.symm i))
  fun j => cells[(a.index j).val]'(by simp [cells])

theorem bank_eq {I T : Type} [a : Bank I] (f : I → T) : bank f = f := by
  funext j
  simp [bank]

inductive Net (p : ℕ) : Type → Type → Type 1 where
  | row {A B : Type} [Fintype B] [Bank B] (k : ℕ) (f : B → Fin k → A × ZMod p) : Net p A B
  | seq {A B C : Type} (f : Net p A B) (g : Net p B C) : Net p A C
  | copies {A B I : Type} [Fintype I] [Bank I] (f : I → Net p A B) : Net p (I × A) (I × B)
  | prep {A B C D : Type} (f : Net p A B) (x : A → ZMod p)
      (g : (B → ZMod p) → Net p C D) : Net p C D

namespace Net
variable {p : ℕ} {A B C I : Type} {R : Type} [CommRing R]

def eval : {R : Type} → [CommRing R] → (ZMod p → R) → {A B : Type} → Net p A B → (A → R) → B → R
  | _, _, c, _, _, @Net.row _ _ _ _ _ k f, x, b => ∑ j : Fin k, c (f b j).2 * x (f b j).1
  | _, _, c, _, _, .seq a b, x, j => eval c b (eval c a x) j
  | _, _, c, _, _, @Net.copies _ _ _ _ _ _ f, x, j => eval c (f j.1) (fun i => x (j.1,i)) j.2
  | _, _, c, _, _, .prep f z g, x, j => eval c (g (eval id f z)) x j

def short (f : Net p A B) := eval id f
def wide (f : Net p A B) := eval (fun a => (a.val : ℤ)) f

theorem eval_sum (c : ZMod p → R) (f : Net p A B) [Fintype I]
    (w : I → R) (v : I → A → R) (j : B) :
    eval c f (fun a => ∑ i, w i * v i a) j =
      ∑ i, w i * eval c f (v i) j := by
  induction f with
  | row k g =>
    simp only [eval,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intros
    ring
  | seq f g i k =>
    simp only [eval]
    have e := funext (i v)
    rw [e]
    exact k _ _
  | copies f ih => exact ih j.1 (fun i a => v i (j.1,a)) j.2
  | prep f z g _ ih => exact ih _ v j

theorem eval_zero (c : ZMod p → R) (f : Net p A B) (j : B) :
    eval c f (fun _ => 0) j = 0 := by
  simpa using eval_sum c f (fun _ : Fin 0 => 0) (fun _ _ => 0) j

theorem eval_mul (c : ZMod p → R) (f : Net p A B) (a : R) (v : A → R) (j : B) :
    eval c f (fun i => a * v i) j = a * eval c f v j := by
  simpa using eval_sum c f (fun _ : Fin 1 => a) (fun _ => v) j

theorem cast_wide [NeZero p] (f : Net p A B) (x : A → ℤ) (j : B) :
    ((wide f x j : ℤ) : ZMod p) = short f (fun i => (x i : ZMod p)) j := by
  unfold wide short
  induction f with
  | row => simp [eval,Int.cast_sum]
  | seq f g i k =>
    simp only [eval]
    rw [k,funext (i x)]
  | copies f ih => exact ih _ _ _
  | prep f z g _ ih => exact ih _ x j

/-- Number of generated operations, including selectors and frozen operations. -/
def count : {A B : Type} → Net p A B → ℕ
  | _, _, @Net.row _ _ B _ _ k _ => (3*k+1)*Fintype.card B
  | _, _, .seq f g => count f + count g
  | _, _, @Net.copies _ _ _ _ _ _ f => ∑ i, count (f i)
  | _, _, .prep f z g => count f + count (g (short f z))

/-- Variable path bound, before scalar gates are expanded by doubling. -/
def span : {A B : Type} → Net p A B → ℕ
  | _, _, @Net.row _ _ _ _ _ k _ => k+1
  | _, _, .seq f g => span f + span g
  | _, _, @Net.copies _ _ _ _ _ _ f => Finset.univ.sup fun i => span (f i)
  | _, _, .prep f z g => span (g (short f z))

def Price (f : Net p A B) (n d : ℕ) : Prop := count f ≤ n ∧ span f ≤ d

theorem Price.seq {f : Net p A B} {g : Net p B C} {a b c d : ℕ}
    (h : Price f a b) (k : Price g c d) : Price (.seq f g) (a+c) (b+d) :=
  ⟨Nat.add_le_add h.1 k.1,Nat.add_le_add h.2 k.2⟩

theorem Price.copies [Fintype I] [Bank I] {f : I → Net p A B} {n d : ℕ} (h : ∀ i, Price (f i) n d) :
    Price (.copies f) (Fintype.card I*n) d := by
  constructor
  · rw [count]
    simpa using (Finset.sum_le_sum (s:=Finset.univ)
      (fun i _ => (h i).1))
  · rw [span]
    exact Finset.sup_le (fun i _ => (h i).2)

theorem Price.relax {f : Net p A B} {a b c d : ℕ}
    (h : Price f a b) (m : a ≤ c) (k : b ≤ d) : Price f c d :=
  ⟨h.1.trans m,h.2.trans k⟩

theorem wide_le [NeZero p] (f : Net p A B) (x : A → ℤ) (m : ℕ)
    (hx : ∀ j, (x j).natAbs ≤ m) (j : B) :
    (wide f x j).natAbs ≤ (2*p)^span f * m := by
  have hp : 0 < p := NeZero.pos p
  induction f generalizing m with
  | row k g =>
    change (∑ t : Fin k, ((g j t).2.val : ℤ) * x (g j t).1).natAbs ≤ (2*p)^(k+1)*m
    have aux : ∀ S : Finset (Fin k), (∑ t ∈ S, ((g j t).2.val : ℤ) * x (g j t).1).natAbs ≤
        S.card * (p*m) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha,Nat.succ_mul,Nat.add_comm]
        apply (Int.natAbs_add_le _ _).trans
        refine Nat.add_le_add ?_ ih
        rw [Int.natAbs_mul,Int.natAbs_natCast]
        exact Nat.mul_le_mul (ZMod.val_lt _).le (hx _)
    have he : k ≤ (2*p)^k :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) k)
    apply (aux Finset.univ).trans
    rw [Finset.card_univ,Fintype.card_fin,← Nat.mul_assoc,pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul he (by omega))
  | seq f g i k =>
    rw [span,pow_add,Nat.mul_comm (_ ^ span f),Nat.mul_assoc]
    exact k _ _ (i x m hx) _
  | copies f ih =>
    apply (ih j.1 (fun i => x (j.1,i)) m (fun i => hx _) j.2).trans
    apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_right (by omega) (Finset.le_sup (f:=fun t => (f t).span) (Finset.mem_univ j.1))
  | prep f z g _ ih => exact ih _ x m hx j

end Net
end Evidence.Fast
