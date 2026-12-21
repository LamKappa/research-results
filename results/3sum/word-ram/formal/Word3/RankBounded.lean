import Word3.RankLoop

/-! Scalar RAM operations on bounded lists and loop ranges. -/

namespace Word3.Rank.Scalar
open Finset
variable {A : Type} {C : Context A} {N f g : A → ℕ}

def firstOr (n d : ℕ) (p : ℕ → Bool) : ℕ := ((List.range n).find? p).getD d

theorem firstOr_le {i n : ℕ} (hi : i ≤ n) (p : ℕ → Bool) : firstOr i n p ≤ n := by
  unfold firstOr
  cases h : (List.range i).find? p with
  | none => exact le_rfl
  | some j => exact le_trans (List.mem_range.mp (List.mem_of_find?_eq_some h)).le hi

theorem firstOr_step {i n : ℕ} (hi : i < n) (p : ℕ → Bool) :
    firstOr (i+1) n p = if firstOr i n p = n then (if p i then i else n) else firstOr i n p := by
  unfold firstOr
  rw [List.range_succ,List.find?_append]
  cases he : (List.range i).find? p with
  | none => cases hv : p i <;> simp [hv]
  | some j =>
    have hj := List.mem_range.mp (List.mem_of_find?_eq_some he)
    simp [show j ≠ n by omega]

theorem firstOr_spec {n : ℕ} {p : ℕ → Bool} (h : ∃ i < n, p i = true) :
    firstOr n n p < n ∧ p (firstOr n n p) = true ∧ ∀ j < firstOr n n p, p j = false := by
  unfold firstOr
  cases he : (List.range n).find? p with
  | none =>
    obtain ⟨i,hi,hv⟩ := h
    exact ((List.find?_eq_none.mp he) i (List.mem_range.mpr hi) hv).elim
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some he)
    obtain ⟨hv,j,hj,heq,hlt⟩ := List.find?_eq_some_iff_getElem.mp he
    rw [List.getElem_range] at heq
    subst i
    exact ⟨hi,hv,fun k hk => by simpa using hlt k hk⟩

namespace Calc

def sum (n : Calc C N) (f : A → ℕ → ℕ)
    (step : ∀ (V : A → ℕ → ℕ) a (ha : C.lo ≤ a),
      Calc (iterCtx C N V a ha) (fun y => f y.1 y.2.val)) :
    Calc C (fun x => ∑ i ∈ range (N x), f x i) :=
  let t := step (fun _ _ => 0) C.lo le_rfl
  let e := n.word+t.word
  let V := fun x j => ∑ i ∈ range j, f x i
  have hv : ∀ x j, j ≤ N x → V x j ≤ C.size x ^ e := by
    intro x j hj
    have h : ∀ i ∈ range j, f x i ≤ C.size x ^ t.word := fun i hi =>
      t.bound ⟨x,⟨i,(mem_range.mp hi).trans_le hj⟩⟩
    unfold V e
    apply le_trans (sum_le_card_nsmul _ _ _ h)
    rw [smul_eq_mul,card_range,pow_add]
    exact Nat.mul_le_mul_right _ (hj.trans (n.bound x))
  n.fold V e hv ((const C 0).congr (by simp [V])) (fun a ha =>
    ((Calc.value N V a ha e hv).add (step V a ha)).congr fun y =>
      (sum_range_succ _ _).symm)

def all (n : Calc C N) (p : A → ℕ → Bool)
    (step : ∀ (V : A → ℕ → ℕ) a (ha : C.lo ≤ a),
      Calc (iterCtx C N V a ha) (fun y => (p y.1 y.2.val).toNat)) :
    Calc C (fun x => ((List.range (N x)).all (p x)).toNat) :=
  let f := fun x i => if p x i then 0 else 1
  let fails := n.sum f (fun V a ha =>
    ((step V a ha).branch (const _ 1) (const _ 0)).congr fun y => by
      unfold f
      cases p y.1 y.2.val <;> rfl)
  (fails.eq (const C 0)).congr fun x => by
    have h : (∑ i ∈ range (N x), f x i) = 0 ↔
        (List.range (N x)).all (p x) = true := by
      rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
      simp [f]
    rw [if_congr h rfl rfl]
    cases (List.range (N x)).all (p x) <;> rfl

def find (n : Calc C N) (p : A → ℕ → Bool)
    (step : ∀ (V : A → ℕ → ℕ) a (ha : C.lo ≤ a),
      Calc (iterCtx C N V a ha) (fun y => (p y.1 y.2.val).toNat)) :
    Calc C (fun x => firstOr (N x) (N x) (p x)) :=
  let V := fun x i => firstOr i (N x) (p x)
  have hv : ∀ x i, i ≤ N x → V x i ≤ C.size x ^ n.word :=
    fun x _ hi => (firstOr_le hi _).trans (n.bound x)
  n.fold V n.word hv (n.congr (by simp [V,firstOr])) (fun a ha =>
    let acc := Calc.value N V a ha _ hv
    let cap := n.under N V a ha
    let idx := n.index V a ha
    ((acc.eq cap).branch acc ((step V a ha).branch cap idx)).congr fun y => by
      unfold V
      rw [firstOr_step y.2.isLt]
      by_cases h : firstOr y.2.val (N y.1) (p y.1) = N y.1 <;>
        cases p y.1 y.2.val <;> simp [h])

def pow (u : Calc C f) (n : Calc C N) (e : ℕ) (hpos : ∀ x, 0 < f x)
    (hbound : ∀ x, f x ^ N x ≤ C.size x ^ e) :
    Calc C (fun x => f x ^ N x) :=
  let V := fun x i => f x ^ i
  have hv : ∀ x i, i ≤ N x → V x i ≤ C.size x ^ e :=
    fun x _ hi => (Nat.pow_le_pow_right (hpos x) hi).trans (hbound x)
  n.fold V e hv ((const C 1).congr (by simp [V])) fun a ha =>
    ((Calc.value N V a ha e hv).mul (u.under N V a ha)).congr fun _ => (pow_succ _ _).symm

def min (u : Calc C f) (v : Calc C g) :
    Calc C (fun x => Min.min (f x) (g x)) :=
  ((u.lt v).branch v u).congr fun x => by
    by_cases h : f x < g x
    · simp [h,min_eq_left h.le]
    · simp [h,min_eq_right (le_of_not_gt h)]

def max (u : Calc C f) (v : Calc C g) :
    Calc C (fun x => Max.max (f x) (g x)) :=
  ((u.lt v).branch u v).congr fun x => by
    by_cases h : f x < g x
    · simp [h,max_eq_right h.le]
    · simp [h,max_eq_left (le_of_not_gt h)]

end Calc
end Word3.Rank.Scalar
