import Word3.ZeroRamBound

/-!
Uniform single-term coefficient computation for each of the three sides.
The term coordinates and tags are data. Only the degree and side are static.
The next module gathers digits using these untrusted-as-address indices.
-/

namespace Word3.Zero.Low.Factor

open Word3.Ram

inductive Side where
  | left | right | target

def component : Side → ℤ → Fin 6 → ℤ
  | .left => xTerm
  | .right => yTerm
  | .target => zTerm

def mono (side : Side) (i : ℕ) (q : Fin 6) : Expr :=
  let x := Expr.reg i
  match side, q with
  | .left, 0 | .right, 1 | .target, 2 => .bin .mul x x
  | .left, 3 | .left, 4 | .right, 3 | .right, 5 => x
  | .target, 3 => .const 2
  | .target, 4 | .target, 5 => .bin .mul (.const (-2)) x
  | _, _ => .const 1

def choices (side : Side) (i tag : ℕ) : List (Fin 6) → Expr
  | [] => .const 0
  | q :: qs =>
    .bin .add (.bin .mul (.bin .eq (.reg tag) (.const (q.val : ℤ))) (mono side i q))
      (choices side i tag qs)

def digitReg (base i : ℕ) := base + 2 + 2*i
def tagReg (base i : ℕ) := digitReg base i + 1

def factors (side : Side) (base : ℕ) {j : ℕ} : List (Fin j) → Expr
  | [] => .const 1
  | i :: is => .bin .mul
    (choices side (digitReg base i.val) (tagReg base i.val) (List.finRange 6))
    (factors side base is)

def tree (side : Side) (base j : ℕ) :=
  Expr.bin .mul (.reg base) (factors side base (List.finRange j))

variable {m : Store} {A L i tag p d j base W : ℕ} {v : ℤ} {q : Fin 6}

theorem component_safe (side : Side) (A : ℕ) : AtomSafe (component side) A := by
  cases side
  · exact xTerm_bound A
  · exact yTerm_bound A
  · exact zTerm_bound A

theorem mono_spec (side : Side) (k : Fin 6) (hi : i < p) (hv : m i = v)
    (hA : v.natAbs ≤ A) (hL : atomBound A ≤ L) :
    Expr.Safe p L m (mono side i k) ∧ (mono side i k).value m = component side v k := by
  have hx := Nat.mul_le_mul hA hA
  unfold atomBound at hL
  cases side <;> fin_cases k <;>
    simp [component, xTerm, yTerm, zTerm, mono, Expr.value, Expr.Safe, Op.eval,
      Int.natAbs_mul, hv, hi] <;> omega

theorem choices_spec (side : Side) (qs : List (Fin 6)) (hn : qs.Nodup)
    (hi : i < p) (hv : m i = v) (ht : tag < p) (hq : m tag = (q.val : ℤ))
    (hA : v.natAbs ≤ A) (hL : atomBound A ≤ L) (hs : 6 ≤ L) :
    Expr.Safe p L m (choices side i tag qs) ∧ (choices side i tag qs).value m =
      if q ∈ qs then component side v q else 0 := by
  induction qs with
  | nil => simp [choices, Expr.Safe, Expr.value]
  | cons k qs ih =>
    obtain ⟨hnot, hnodup⟩ := List.nodup_cons.mp hn
    obtain ⟨h₁, e₁⟩ := mono_spec side k hi hv hA hL
    obtain ⟨h₂, e₂⟩ := ih hnodup
    have h₃ : Expr.Safe p L m (.bin .eq (.reg tag) (.const (k.val : ℤ))) := by
      simp only [Expr.Safe, Expr.value, Op.eval, hq, Int.natAbs_natCast]
      refine ⟨⟨ht, by omega⟩, by omega, ?_⟩
      split <;> simp; omega
    have hval : Op.eval .eq (m tag) (k.val : ℤ) = if q = k then 1 else 0 := by
      simp [Op.eval, hq, Fin.ext_iff]
    have hcomp := (component_safe side A v hA q).trans hL
    have hmul : Expr.Safe p L m (.bin .mul
        (.bin .eq (.reg tag) (.const (k.val : ℤ))) (mono side i k)) := by
      refine ⟨h₃, h₁, ?_⟩
      change (Op.eval .eq (m tag) (k.val : ℤ) * (mono side i k).value m).natAbs ≤ L
      rw [hval, e₁]
      by_cases he : q = k
      · subst k; simpa using hcomp
      · simp [he]
    rw [choices]
    refine ⟨⟨hmul, h₂, ?_⟩, ?_⟩
    · change (Op.eval .eq (m tag) (k.val : ℤ) * (mono side i k).value m +
        (choices side i tag qs).value m).natAbs ≤ L
      rw [hval, e₁, e₂]
      by_cases he : q = k
      · subst k; simpa [hnot] using hcomp
      · by_cases hmem : q ∈ qs
        · simpa [he, hmem] using hcomp
        · simp [he, hmem]
    · change Op.eval .eq (m tag) (k.val : ℤ) * (mono side i k).value m +
        (choices side i tag qs).value m = _
      rw [hval, e₁, e₂]
      by_cases he : q = k
      · subst k; simp [hnot]
      · simp [he]

structure Gathered (base : ℕ) (m : Store) (x : Digits d) (t : Term d j) : Prop where
  digit : ∀ k, m (digitReg base k.val) = x (t k).1
  kind : ∀ k, m (tagReg base k.val) = ((t k).2.val : ℤ)

theorem factors_spec (side : Side) {x : Digits d} {t : Term d j}
    (hs : Gathered base m x t) (hx : ∀ k, (x k).natAbs ≤ A) (hL : atomBound A ≤ L)
    (hc : 6 ≤ L) (hp : atomBound A ^ j ≤ L)
    (is : List (Fin j)) (hn : is.length ≤ j) :
    let e := factors side base is
    Expr.Safe (digitReg base j) L m e ∧
    e.value m = (is.map fun k => component side (x (t k).1) (t k).2).prod ∧
    (e.value m).natAbs ≤ atomBound A ^ is.length := by
  induction is with
  | nil => simp [factors, Expr.Safe, Expr.value]; omega
  | cons k ks ih =>
    rw [List.length_cons] at hn
    obtain ⟨h₁, e₁⟩ := choices_spec (p := digitReg base j) side (List.finRange 6)
      (List.nodup_finRange 6) (by unfold digitReg; omega) (hs.digit k)
      (by unfold tagReg digitReg; omega) (hs.kind k) (hx _) hL hc
    simp only [List.mem_finRange, ↓reduceIte] at e₁
    obtain ⟨h₂, e₂, hbound⟩ := ih (by omega)
    have hmul :
        ((choices side (digitReg base k.val) (tagReg base k.val) (List.finRange 6)).value m *
          (factors side base ks).value m).natAbs ≤ atomBound A^(ks.length+1) := by
      rw [Int.natAbs_mul, e₁, Nat.pow_succ']
      exact Nat.mul_le_mul (component_safe _ _ _ (hx _) _) hbound
    have hlim := (Nat.pow_le_pow_right (atomBound_pos _) hn).trans hp
    refine ⟨⟨h₁, h₂, hmul.trans hlim⟩, ?_, hmul⟩
    simp only [factors, Expr.value, Op.eval, e₁, e₂, List.map_cons, List.prod_cons]

theorem tree_spec (side : Side) {x : Digits d} {t : Term d j}
    (hs : Gathered base m x t) (hx : ∀ k, (x k).natAbs ≤ A) (hL : atomBound A ≤ L)
    (hc : 6 ≤ L) (hp : atomBound A ^ j ≤ L)
    (hw : (m base).natAbs ≤ W) (hwL : W ≤ L) (hm : W * atomBound A^j ≤ L) :
    Expr.Safe (digitReg base j) L m (tree side base j) ∧
    (tree side base j).value m = assign (component side) x (m base) t := by
  obtain ⟨he, hv, hn⟩ := factors_spec side hs hx hL hc hp (List.finRange j) (by simp)
  simp only [List.length_finRange] at hn
  refine ⟨⟨⟨by unfold digitReg; omega, hw.trans hwL⟩, he, ?_⟩, ?_⟩
  · change (m base * (factors side base (List.finRange j)).value m).natAbs ≤ L
    rw [Int.natAbs_mul]
    exact (Nat.mul_le_mul hw hn).trans hm
  · simp only [tree, Expr.value, Op.eval, hv, assign, evalFactor]
    simp [List.finRange, Function.comp_def]

end Word3.Zero.Low.Factor
