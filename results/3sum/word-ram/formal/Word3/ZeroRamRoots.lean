import Word3.Zero
import Word3.ZeroRamExpr

/-!
Fixed expression trees over a candidate tuple and an input moment block.
The degree and hence the expression syntax are fixed before any input.
-/

namespace Word3.Zero.Low

open Word3.Ram

def rootsExp (skipZero : Bool) (src : ℕ) : List ℕ → ℕ → Expr
  | [], j => .reg (src+j)
  | i :: is, j =>
    let a := rootsExp skipZero src is j
    let b := rootsExp skipZero src is (j+1)
    let e := Expr.bin .sub (.bin .mul (.reg i) a) b
    if skipZero then .test i a e else e

def denExp : List ℕ → Expr
  | [] => .const 1
  | i :: is => .test i (denExp is) (.bin .mul (.reg i) (denExp is))

def channelExp (src : ℕ) (is : List ℕ) : Expr :=
  .bin .div (rootsExp true src is 0) (denExp is)

def active (skipZero : Bool) (ts : List ℕ) := if skipZero then positiveRoots ts else ts

def Holds (p B : ℕ) (m : Store) (is ts : List ℕ) :=
  List.Forall₂ (fun i t => i < p ∧ t ≤ B ∧ m i = (t : ℤ)) is ts

variable {p B P J src j w : ℕ} {m : Store} {is ts : List ℕ} {u : ℕ → ℤ}

theorem Holds.append {ks us : List ℕ} (ha : Holds p B m is ts) (hb : Holds p B m ks us) :
    Holds p B m (is ++ ks) (ts ++ us) := by
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact List.Forall₂.cons h ih

private theorem step_bound {t k : ℕ} {a b : ℤ} (hp : 1 ≤ P) (ht : t ≤ B)
    (hx : a.natAbs ≤ P * (B+1)^k) (hy : b.natAbs ≤ P * (B+1)^k) :
    let U := P * (B+1)^(k+1)
    t ≤ U ∧ ((t : ℤ)*a).natAbs ≤ U ∧ ((t : ℤ)*a-b).natAbs ≤ U ∧ a.natAbs ≤ U := by
  have hn : 1 ≤ P*(B+1)^k := Nat.mul_pos hp (Nat.one_le_pow _ _ (by omega))
  have hn' : t ≤ B * (P * (B+1)^k) := ht.trans (by simpa using Nat.mul_le_mul_left B hn)
  have hm : ((t : ℤ)*a).natAbs ≤ B * (P * (B+1)^k) := by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul ht hx
  have hs := Int.natAbs_sub_le ((t : ℤ)*a) b
  have he : P*(B+1)^(k+1) = B*(P*(B+1)^k) + P*(B+1)^k := by rw [pow_succ]; ring
  dsimp only
  omega

theorem rootsExp_spec (sz : Bool) (hr : Holds p B m is ts) (hp : 1 ≤ P)
    (hm : ∀ l ≤ J, src+l < p ∧ m (src+l) = u l ∧ (u l).natAbs ≤ P)
    (hj : j+ts.length ≤ J) (hw : P*(B+1)^J ≤ w) :
    Expr.Safe p w m (rootsExp sz src is j) ∧
    (rootsExp sz src is j).value m = applyRoots u (active sz ts) j ∧
    ((rootsExp sz src is j).value m).natAbs ≤ P*(B+1)^ts.length := by
  induction hr generalizing j with
  | nil =>
    obtain ⟨ha, hv, hu⟩ := hm j hj
    have hle : P ≤ P*(B+1)^J := by
      simpa using Nat.mul_le_mul_left P (Nat.one_le_pow J (B+1) (by omega))
    have hx : active sz [] = [] := by cases sz <;> rfl
    simp only [rootsExp, Expr.Safe, Expr.value, hv, hx, applyRoots, List.length_nil, pow_zero,
      mul_one]
    exact ⟨⟨ha, hu.trans (hle.trans hw)⟩, trivial, hu⟩
  | @cons i t is ts h _ ih =>
    obtain ⟨hi, ht, hit⟩ := h
    simp only [List.length_cons] at hj
    obtain ⟨hsa, hea, hna⟩ := ih (j := j) (by omega)
    obtain ⟨hsb, heb, hnb⟩ := ih (j := j+1) (by omega)
    obtain ⟨ht', hm', hd', ha'⟩ := step_bound hp ht hna hnb
    have hlim : P*(B+1)^(ts.length+1) ≤ w :=
      (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by omega) (by omega))).trans hw
    have hstep : Expr.Safe p w m (.bin .sub
        (.bin .mul (.reg i) (rootsExp sz src is j)) (rootsExp sz src is (j+1))) := by
      simp only [Expr.Safe, Expr.value, Op.eval, hit, Int.natAbs_natCast]
      exact ⟨⟨⟨hi, ht'.trans hlim⟩, hsa, hm'.trans hlim⟩, hsb, hd'.trans hlim⟩
    rw [hea, heb] at hd'
    rw [hea] at ha'
    cases sz with
    | false =>
      refine ⟨hstep, ?_, ?_⟩
      · simp only [rootsExp, Bool.false_eq_true, ↓reduceIte, Expr.value, Op.eval, hit, hea, heb,
          active, applyRoots]
      · simpa only [rootsExp, Bool.false_eq_true, ↓reduceIte, Expr.value, Op.eval, hit, hea, heb,
          List.length_cons] using hd'
    | true =>
      by_cases hz : t = 0
      · have hzero : m i = 0 := by simp [hit, hz]
        have he : active true (t :: ts) = active true ts := by simp [active, positiveRoots, hz]
        simp only [rootsExp, ↓reduceIte, Expr.Safe, Expr.value, hzero, he, List.length_cons]
        exact ⟨⟨hi, hsa⟩, hea, hea.symm ▸ ha'⟩
      · have hzero : m i ≠ 0 := by simp [hit, hz]
        have he : active true (t :: ts) = t :: active true ts := by
          simp [active, positiveRoots, hz]
        rw [rootsExp, he, List.length_cons]
        simp only [↓reduceIte, Expr.Safe, Expr.value, hzero, applyRoots]
        refine ⟨⟨hi, hstep⟩, ?_, ?_⟩
        · simp only [Op.eval, hit, hea, heb]
        · simpa only [Op.eval, hit, hea, heb] using hd'

theorem denExp_spec (hr : Holds p B m is ts) (hp : 1 ≤ P)
    (hn : ts.length ≤ J) (hw : P*(B+1)^J ≤ w) :
    Expr.Safe p w m (denExp is) ∧ (denExp is).value m = denom (positiveRoots ts) ∧
    ((denExp is).value m).natAbs ≤ P*(B+1)^ts.length := by
  induction hr with
  | nil =>
    have hle : 1 ≤ w := Nat.le_trans (Nat.mul_pos hp (Nat.one_le_pow J (B+1) (by omega))) hw
    exact ⟨hle, rfl, by simpa [denExp, Expr.value] using hp⟩
  | @cons i t is ts h _ ih =>
    obtain ⟨hi, ht, hit⟩ := h
    simp only [List.length_cons] at hn
    obtain ⟨hs, he, hx⟩ := ih (by omega)
    obtain ⟨ht', hm', _, ha'⟩ := step_bound hp ht hx hx
    have hlim : P*(B+1)^(ts.length+1) ≤ w :=
      (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by omega) hn)).trans hw
    by_cases hz : t = 0
    · have hzero : m i = 0 := by simp [hit, hz]
      have he' : positiveRoots (t :: ts) = positiveRoots ts := by simp [positiveRoots, hz]
      simp only [denExp, Expr.Safe, Expr.value, hzero, ↓reduceIte, he', List.length_cons]
      exact ⟨⟨hi, hs⟩, he, ha'⟩
    · have hzero : m i ≠ 0 := by simp [hit, hz]
      have he' : positiveRoots (t :: ts) = t :: positiveRoots ts := by simp [positiveRoots, hz]
      simp only [denExp, Expr.Safe, Expr.value, hzero, ↓reduceIte, he', List.length_cons, Op.eval]
      simp only [hit, Int.natAbs_natCast, denom]
      exact ⟨⟨hi, ⟨hi, ht'.trans hlim⟩, hs, hm'.trans hlim⟩, by rw [he], hm'⟩

theorem channelExp_spec (hr : Holds p B m is ts) (hp : 1 ≤ P)
    (hm : ∀ l ≤ J, src+l < p ∧ m (src+l) = u l ∧ (u l).natAbs ≤ P)
    (hn : ts.length ≤ J) (hw : P*(B+1)^J ≤ w) :
    Expr.Safe p w m (channelExp src is) ∧ (channelExp src is).value m = readChannel ts u := by
  obtain ⟨hsx, hex, hx⟩ := rootsExp_spec true hr hp hm (j := 0) (by omega) hw
  obtain ⟨hsy, hey, _⟩ := denExp_spec hr hp hn hw
  have hmax : ((rootsExp true src is 0).value m).natAbs ≤ w := hsx.width
  rw [hex] at hmax
  simp only [channelExp, Expr.Safe, Expr.value, Op.eval, hex, hey, denom_ne_zero, ↓reduceIte]
  exact ⟨⟨hsx, hsy, (Int.natAbs_ediv_le_natAbs _ _).trans hmax⟩, rfl⟩

end Word3.Zero.Low
