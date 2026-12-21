import Word3.RankGateRam
import Word3.RankTrace

/-!
Executable three-gate scan. Programs for the score calculations are explicit
parameters. They must be real instruction trees with run proofs and prices.
The second and third programs are only required on their reached domains.
Registers 5,6,7 are the remaining count, ordinal and one, 8–10 contain the old
scores, 11–13 cache the accepted scores. Registers 0–4 are scratch.
-/

namespace Word3.Rank.ScanRam
open Word3.Ram
variable {M : Type} {I m u : Store} {r s w j : ℕ}

structure Context (M : Type) where
  checks : Checks M
  count : ℕ
  row : ℕ → M
  data : Store → Prop
  frame : ∀ {m u}, data m → (∀ a, 14 ≤ a → u a = m a) → data u

structure Header (C : Context M) (j : ℕ) (m : Store) : Prop where
  left : m 5 = ↑(C.count-j)
  curr : m 6 = ↑j
  one : m 7 = 1
  a : m 8 = ↑C.checks.first.before
  b : m 9 = ↑C.checks.second.before
  c : m 10 = ↑C.checks.third.before
  data : C.data m

structure GoodWidth (w : ℕ) (T : Test M) : Prop where
  fits : GateRam.FitsTest w T
  denom : 0 < T.denominator
  gain : 0 < T.gain

structure Space (C : Context M) (s w : ℕ) : Prop where
  registers : 14 ≤ s
  width : s ≤ w
  indices : C.count ≤ w
  a : GoodWidth w C.checks.first
  b : GoodWidth w C.checks.second
  c : GoodWidth w C.checks.third

structure Evaluation where
  code : Code
  price : ℕ → ℕ

structure Stages where
  a : Evaluation
  b : Evaluation
  c : Evaluation

def Evaluates (C : Context M) (I : Store) (r s w : ℕ) (e : Evaluation)
    (T : Test M) (mask : M → Prop) : Prop :=
  ∀ j < C.count, mask (C.row j) → ∀ m, Header C j m →
    ∃ out t, Run I r s w e.code m out t ∧ t ≤ e.price j ∧
      out 0 = ↑(T.value (C.row j)) ∧ C.data out ∧ ∀ i, 5 ≤ i → i < 14 → out i = m i

structure Evaluations (C : Context M) (I : Store) (r s w : ℕ) (E : Stages) : Prop where
  a : Evaluates C I r s w E.a C.checks.first (fun _ => True)
  b : Evaluates C I r s w E.b C.checks.second C.checks.first.Pass
  c : Evaluates C I r s w E.c C.checks.third C.checks.Reached

def call (e : Evaluation) (T : Test M) (old new : ℕ) : Code :=
  .seq e.code
    (.seq (.atom (.copy 1 old))
      (.seq (.atom (.copy new 0)) (GateRam.code T.denominator T.gain)))

def advance : Code :=
  .seq (.atom (.bin 6 .add 6 7)) (.atom (.bin 5 .sub 5 7))

def accept : Code := .atom (.const 5 0)

def third (R : Checks M) (E : Stages) : Code :=
  .seq (call E.c R.third 10 13) (.test 4 accept advance)

def second (R : Checks M) (E : Stages) : Code :=
  .seq (call E.b R.second 9 12) (.test 4 (third R E) advance)

def body (R : Checks M) (E : Stages) : Code :=
  .seq (call E.a R.first 8 11) (.test 4 (second R E) advance)

def scan (R : Checks M) (E : Stages) : Code := .loop 5 (body R E)

variable {C : Context M} {E : Stages}

theorem GoodWidth.old {T : Test M} (h : GoodWidth w T) (i : M) : T.before ≤ w :=
  (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) h.gain)).trans (h.fits i).right

theorem GoodWidth.val {T : Test M} (h : GoodWidth w T) (i : M) : T.value i ≤ w :=
  (Nat.le_mul_of_pos_right _ h.denom).trans (h.fits i).left

theorem call_run {e : Evaluation} {T : Test M} {mask : M → Prop}
    (eval : Evaluates C I r s w e T mask) (width : GoodWidth w T) (h : Space C s w)
    (hj : j < C.count) (ok : mask (C.row j)) (hm : Header C j m)
    {old new : ℕ} (ho : 8 ≤ old) (ho' : old ≤ 10) (hn : 11 ≤ new) (hn' : new ≤ 13)
    (read : m old = ↑T.before) :
    ∃ out t, Run I r s w (call e T old new) m out t ∧ t ≤ e.price j + 119 ∧
      Header C j out ∧ (out 4 = 0 ↔ T.Pass (C.row j)) ∧
      out new = ↑(T.value (C.row j)) ∧ ∀ i, 11 ≤ i → i < new → out i = m i := by
  obtain ⟨u,t,hr,ht,hval,hdata,hpres⟩ := eval j hj ok m hm
  have hs := h.registers
  have hw := h.width
  let v := set u 1 T.before
  let z := set v new (T.value (C.row j))
  have r₁ : Run I r s w (.atom (.copy 1 old)) u v 16 :=
    DotRam.atom_value (i := .copy 1 old) (z := ↑T.before)
      (by simp [Instr.access];omega) ((hpres old (by omega) (by omega)).trans read)
      (by rw [Int.natAbs_natCast];exact width.old (C.row j))
  have hv : v 0 = ↑(T.value (C.row j)) := (set_ne _ _ (by decide)).trans hval
  have r₂ : Run I r s w (.atom (.copy new 0)) v z 16 :=
    DotRam.atom_value (i := .copy new 0) (z := ↑(T.value (C.row j)))
      (by simp [Instr.access];omega) hv
      (by rw [Int.natAbs_natCast];exact width.val _)
  have hz₀ : z 0 = ↑(T.value (C.row j)) := (set_ne _ _ (by omega)).trans hv
  have hz₁ : z 1 = ↑T.before := (set_ne _ _ (by omega)).trans (set_same _ _ _)
  obtain ⟨out,run,flag,keep⟩ := GateRam.run_test (s := s) I r (by omega) T (C.row j)
    width.fits (by omega) hz₀ hz₁
  have preserved (i) (h₀ : 5 ≤ i) (hne : i ≠ new) : out i = u i :=
    (keep i (Or.inr h₀)).trans ((set_ne _ _ hne).trans (set_ne _ _ (by omega)))
  have lower (i) (h₀ : 5 ≤ i) (h₁ : i < new) : out i = m i :=
    (preserved i h₀ h₁.ne).trans (hpres i h₀ (by omega))
  have rd := C.frame (u := out) hdata (fun i hi => preserved _ (by omega) (by omega))
  refine ⟨_,_,.seq hr (.seq r₁ (.seq r₂ run)),by omega,?_,flag,
    (keep _ (Or.inr (by omega))).trans (set_same _ _ _), fun i hi h' => lower i (by omega) h'⟩
  exact ⟨(lower _ (by decide) (by omega)).trans hm.left,(lower _ (by decide) (by omega)).trans hm.curr,
    (lower _ (by decide) (by omega)).trans hm.one,(lower _ (by decide) (by omega)).trans hm.a,
    (lower _ (by decide) (by omega)).trans hm.b,(lower _ (by decide) (by omega)).trans hm.c,rd⟩

end Word3.Rank.ScanRam
