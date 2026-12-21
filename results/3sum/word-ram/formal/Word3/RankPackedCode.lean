import Word3.RankPackedMul

/-! Finite-field multiplication and one menu entry compiled to the same
short-word machine. An iterate is stored as one bounded integer, so nested
function values cannot trigger repeated evaluation of prior iterates. -/

namespace Word3.Rank.Scalar
open Packed Finset

variable {A : Type} {C : Context A} {N U V I J B : A → ℕ}

def Calc.iterate (n : Calc C N) (v : Calc C V) (f : A → ℕ → ℕ)
    (bound : ∀ x y, f x y ≤ C.size x)
    (step : ∀ (G : A → ℕ → ℕ) a (ha : C.lo ≤ a),
      Calc (iterCtx C N G a ha) (fun y => G y.1 y.2.val) →
      Calc (iterCtx C N G a ha) (fun y => f y.1 (G y.1 y.2.val))) :
    Calc C (fun x => (f x)^[N x] (V x)) :=
  let G := fun x i => (f x)^[i] (V x)
  let e := Max.max 1 v.word
  have hg : ∀ x i, i ≤ N x → G x i ≤ C.size x ^ e := by
    intro x i _
    cases i with
    | zero => exact (v.bound x).trans (power_mono (C.two x) (le_max_right _ _))
    | succ i =>
      unfold G
      rw [Function.iterate_succ_apply']
      have hu := power_mono (C.two x) (show 1 ≤ e by unfold e;omega)
      rw [pow_one] at hu
      exact (bound x _).trans hu
  n.fold G e hg v (fun a ha =>
    (step G a ha (Calc.value N G a ha e hg)).congr fun x =>
      (Function.iterate_succ_apply' _ _ _).symm)

namespace Degree
variable {p : ℕ} [hp : Fact p.Prime] (L : Degree C p)

def packCode (f : A → ℕ → ℕ)
    (step : ∀ (G : A → ℕ → ℕ) a (ha : C.lo ≤ a),
      Calc (iterCtx C L.len G a ha) (fun y => f y.1 y.2.val)) :
    Calc C (fun x => packN p (L.len x) (f x)) :=
  L.count.sum (fun x i => f x i * p^(L.len x-1-i)) fun G a ha =>
    (step G a ha).mul ((L.under L.len G a ha).basis (L.count.index G a ha))

def entryCode (b : Calc C B) (i : Calc C I) (j : Calc C J) :
    Calc C (fun x => entry p (L.len x) (B x) (I x) (J x)) :=
  let i' := i.add (Calc.const C 1)
  let neg := (Calc.const C p).subLe (L.extract b j) (fun _ => (digit_lt _ _ _).le)
  ((i'.lt L.count).branch neg (j.eq i')).congr fun x => by
    by_cases h : I x+1 < L.len x <;> simp [entry,h]

def shiftDigitCode (b : Calc C B) (v : Calc C V) (j : Calc C J) :
    Calc C (fun x => shiftDigit p (L.len x) (B x) (V x) (J x)) :=
  let f := fun x i => digit p (L.len x) (V x) i * entry p (L.len x) (B x) i (J x)
  let total := L.count.sum f fun G a ha =>
    let D := L.under L.len G a ha
    let i := L.count.index G a ha
    (D.extract (v.under L.len G a ha) i).mul
      (D.entryCode (b.under L.len G a ha) i (j.under L.len G a ha))
  total.mod (Calc.const C p) (fun _ => hp.out.pos)

def shiftCode (b : Calc C B) (v : Calc C V) :
    Calc C (fun x => shiftN p (L.len x) (B x) (V x)) :=
  L.packCode (fun x => shiftDigit p (L.len x) (B x) (V x)) fun G a ha =>
    (L.under L.len G a ha).shiftDigitCode (b.under L.len G a ha)
      (v.under L.len G a ha) (L.count.index G a ha)

def shiftMany (b : Calc C B) (v : Calc C V) (i : Calc C I) :
    Calc C (fun x => (shiftN p (L.len x) (B x))^[I x] (V x)) :=
  i.iterate v (fun x => shiftN p (L.len x) (B x))
    (fun x y => by rw [shiftN_eq]; exact (pack_lt _).le.trans (L.fits x))
    (fun G a ha acc => (L.under I G a ha).shiftCode (b.under I G a ha) acc)

def mulDigitCode (b : Calc C B) (u : Calc C U) (v : Calc C V) (j : Calc C J) :
    Calc C (fun x => mulDigit p (L.len x) (B x) (U x) (V x) (J x)) :=
  let f := fun x i => digit p (L.len x) (U x) i *
    digit p (L.len x) ((shiftN p (L.len x) (B x))^[i] (V x)) (J x)
  let total := L.count.sum f fun G a ha =>
    let D := L.under L.len G a ha
    let i := L.count.index G a ha
    let pow := D.shiftMany (b.under L.len G a ha) (v.under L.len G a ha) i
    (D.extract (u.under L.len G a ha) i).mul (D.extract pow (j.under L.len G a ha))
  total.mod (Calc.const C p) (fun _ => hp.out.pos)

def mulCode (b : Calc C B) (u : Calc C U) (v : Calc C V) :
    Calc C (fun x => mulN p (L.len x) (B x) (U x) (V x)) :=
  L.packCode (fun x => mulDigit p (L.len x) (B x) (U x) (V x)) fun G a ha =>
    (L.under L.len G a ha).mulDigitCode (b.under L.len G a ha)
      (u.under L.len G a ha) (v.under L.len G a ha) (L.count.index G a ha)

def mulMany (b : Calc C B) (u : Calc C U) (v : Calc C V) (i : Calc C I) :
    Calc C (fun x => (mulN p (L.len x) (B x) (U x))^[I x] (V x)) :=
  i.iterate v (fun x => mulN p (L.len x) (B x) (U x))
    (fun x y => by rw [mulN_eq]; exact (pack_lt _).le.trans (L.fits x))
    (fun G a ha acc =>
      (L.under I G a ha).mulCode (b.under I G a ha) (u.under I G a ha) acc)

def coeffCode (b : Calc C B) (u : Calc C U) (v : Calc C V) (i : Calc C I) :
    Calc C (fun x => coeff p (L.len x) (B x) (U x) (V x) (I x)) :=
  L.extract (L.mulMany b u v i) (Calc.const C 0)

end Degree
end Word3.Rank.Scalar
