import Word3.RankPacking

/-! Integer construction of the extension degree. The search powers are
saturated at the threshold, including those beyond the first good degree. -/

namespace Word3.Rank.Scalar
open Packed
variable {A : Type} {C : Context A} {p : ℕ} [hp : Fact p.Prime]
variable {N T X J : A → ℕ}

theorem saturated_step (t i : ℕ) :
    min (p^(i+1)) t = min ((min (p^i) t)*p) t := by
  rw [pow_succ]
  rcases le_total (p^i) t with h|h
  · rw [min_eq_left h]
  · have hi : t ≤ t*p := Nat.le_mul_of_pos_right _ hp.out.pos
    rw [min_eq_right h,min_eq_right (hi.trans (Nat.mul_le_mul_right _ h)),min_eq_right hi]

def saturated (p : ℕ) [Fact p.Prime] (t : Calc C T) (n : Calc C N) :
    Calc C (fun x => min (p^(N x)) (T x)) :=
  let V := fun x i => min (p^i) (T x)
  have hv : ∀ x i, i ≤ N x → V x i ≤ C.size x ^ t.word :=
    fun x _ _ => (min_le_right _ _).trans (t.bound x)
  n.fold V t.word hv (((Calc.const C 1).min t).congr fun _ => by simp [V]) fun a ha =>
    ((((Calc.value N V a ha _ hv).mul (Calc.const _ p)).min (t.under N V a ha))).congr
      fun _ => (saturated_step _ _).symm

def largePower (p T i : ℕ) : Bool := decide (min (p^i) T = T)

theorem clog_first {T : ℕ} (ht : 1 < T) :
    firstOr T T (largePower p T) = Nat.clog p T := by
  have hsmall : Nat.clog p T < T := by
    have h : T ≤ p^(T-1) := by
      have ht' := (Nat.lt_two_pow_self (n := T-1)).trans_le (Nat.pow_le_pow_left hp.out.two_le _)
      omega
    have : Nat.clog p T ≤ T-1 := (Nat.clog_le_iff_le_pow hp.out.one_lt).mpr h
    omega
  have pass : largePower p T (Nat.clog p T) = true :=
    decide_eq_true (min_eq_right (Nat.le_pow_clog hp.out.one_lt _))
  obtain ⟨_,he,hmin⟩ := firstOr_spec (p := largePower p T) ⟨_,hsmall,pass⟩
  apply le_antisymm
  · by_contra! h
    exact Bool.noConfusion ((hmin _ h).symm.trans pass)
  · apply (Nat.clog_le_iff_le_pow hp.out.one_lt).mpr
    exact (min_eq_right_iff.mp (of_decide_eq_true he))

def Calc.clog (p : ℕ) [Fact p.Prime] (t : Calc C T) (ht : ∀ x, 1 < T x) :
    Calc C (fun x => Nat.clog p (T x)) :=
  (t.find (fun x i => largePower p (T x) i) (fun V a ha =>
    let cap := t.under T V a ha
    ((saturated p cap (t.index V a ha)).eq cap).congr fun y => by
      simp [largePower,Bool.toNat])).congr fun x => clog_first (ht x)

structure Degree (C : Context A) (p : ℕ) where
  len : A → ℕ
  count : Calc C len
  positive : ∀ x, 0 < len x
  fits : ∀ x, p^(len x) ≤ C.size x

namespace Degree
variable (L : Degree C p)

def under (N : A → ℕ) (V : A → ℕ → ℕ) (a : ℕ) (ha : C.lo ≤ a) :
    Degree (iterCtx C N V a ha) p where
  len x := L.len x.1
  count := L.count.under N V a ha
  positive x := L.positive x.1
  fits x := L.fits x.1

def size : Calc C (fun x => p^(L.len x)) :=
  (Calc.const C p).pow L.count 1 (fun _ => hp.out.pos) (by simpa using L.fits)

def basis (i : Calc C J) : Calc C (fun x => p^(L.len x-1-J x)) :=
  (Calc.const C p).pow ((L.count.sub (Calc.const C 1)).sub i) 1 (fun _ => hp.out.pos)
    (fun x => by rw [pow_one]; exact
      (Nat.pow_le_pow_right hp.out.pos (by omega : L.len x - 1 - J x ≤ L.len x)).trans (L.fits x))

def extract (u : Calc C X) (i : Calc C J) :
    Calc C (fun x => digit p (L.len x) (X x) (J x)) :=
  let rem := (u.div (L.basis i)).mod (Calc.const C p) (fun _ => hp.out.pos)
  ((i.lt L.count).branch (Calc.const C 0) rem).congr fun x => by
    by_cases h : J x < L.len x <;> simp [digit,h]

end Degree

def setup (p K : ℕ) [Fact p.Prime] {D : A → ℕ} (d : Calc C D)
    (hB : ∀ x, p*fieldSizeTarget p (D x) K ≤ C.size x) : Degree C p :=
  let target := (Calc.const C 2).max ((Calc.const C (p^(2*K))).mul d)
  {len := fun x => extensionDegree p (D x) K
   count := Calc.clog p target (fun x => target_gt_one p (D x) K)
   positive := fun x => degree_pos p (D x) K
   fits := fun x => (degree_upper p (D x) K).trans (hB x)}

end Word3.Rank.Scalar
