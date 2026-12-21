import Word3.RankObserved
import Word3.RankRun

/-! Staged scan and cost of triggered correction expansions. The first accepted
index and the three selected scores are returned together. Previous scores can
be retained; no full enumeration of an old tuple set is needed to replay a test.
This counts row candidates and returned records, not machine instructions. -/

namespace Word3.Rank
variable {M A E : Type} {p d h l k K ell : ℕ} [hp : Fact p.Prime]

structure Scores where
  a : ℕ
  b : ℕ
  c : ℕ

namespace Checks

def current (R : Checks M) : Scores := ⟨R.first.before,R.second.before,R.third.before⟩

def atIndex (R : Checks M) (i : M) : Scores :=
  ⟨R.first.value i,R.second.value i,R.third.value i⟩

def cached (R : Checks M) (v : Scores) : Checks M :=
  ⟨{R.first with before := v.a},{R.second with before := v.b},{R.third with before := v.c}⟩

theorem cached_eq {R : Checks M} {v : Scores} (hv : R.current = v) : R.cached v = R := by
  subst v
  rfl

def attempt (R : Checks M) (i : M) : Option (M × Scores) :=
  let x := R.first.value i
  if x * R.first.denominator ≤ 8 * R.first.gain * R.first.before then
    let y := R.second.value i
    if y * R.second.denominator ≤ 8 * R.second.gain * R.second.before then
      let z := R.third.value i
      if z * R.third.denominator ≤ 8 * R.third.gain * R.third.before then
        some (i,⟨x,y,z⟩)
      else none
    else none
  else none

def scan (R : Checks M) (xs : List M) : Option (M × Scores) :=
  xs.findSome? R.attempt

theorem attempt_ok (R : Checks M) (i : M) :
    R.attempt i = if Test.check R.first R.second R.third i then some (i,R.atIndex i) else none := by
  unfold attempt atIndex Test.check Test.Pass
  dsimp only
  split
  · split
    · split <;> simp_all
    · simp
  · simp

theorem scan_of_pick {R : Checks M} {xs : List M} {i : M}
    (h : Test.pick R.first R.second R.third xs = some i) :
    R.scan xs = some (i,R.atIndex i) := by
  obtain ⟨hi,pre,post,he,hp⟩ := List.find?_eq_some_iff_append.mp h
  refine List.findSome?_eq_some_iff.mpr ⟨pre,i,post,he,?_,?_⟩
  · rw [attempt_ok,hi]; rfl
  intro j hj
  have h₀ : Test.check R.first R.second R.third j = false := by
    simpa using hp j hj
  rw [attempt_ok,h₀]
  rfl

theorem observed_attempt (R : Checks M) (a b c : M → ℕ) (i : M)
    (ha : a i = R.first.value i) (hb : R.first.Pass i → b i = R.second.value i)
    (hc : R.Reached i → c i = R.third.value i) :
    (R.observe a b c).attempt i = R.attempt i := by
  rw [attempt_ok,attempt_ok,R.check_equal a b c i ha hb hc]
  split
  · rename_i he
    have acc := (Test.check_true _ _ _ _).mp he
    simp [observe,atIndex,ha,hb acc.1,hc ⟨acc.1,acc.2.1⟩]
  · rfl

theorem observed_scan (R : Checks M) (before : Scores) (a b c : M → ℕ) (xs : List M)
    (prev : R.current = before) (ha : ∀ i, a i = R.first.value i)
    (hb : ∀ i, R.first.Pass i → b i = R.second.value i)
    (hc : ∀ i, R.Reached i → c i = R.third.value i) :
    ((R.cached before).observe a b c).scan xs = R.scan xs := by
  rw [cached_eq prev]
  have eq : (R.observe a b c).attempt = R.attempt :=
    funext fun i => R.observed_attempt _ _ _ _ (ha i) (hb i) (hc i)
  rw [scan,scan,eq]

end Checks

namespace Data

variable [DecidableEq A] (D : Data A p d) (P : Plan p d h l)

def expansions (S : Returns E p d ell) (k Y Ystar : ℕ) (i : Index p d (2*k)) : ℕ :=
  if (D.tailChecks P S k).first.Pass i then
    if (D.tailChecks P S k).second.Pass i then
      (S.trial (menu p d (2*k) i)).count (chosenLevel ell (Y*p) Ystar)
    else 0
  else 0

private theorem expansion_sum {S : Returns E p d ell} (hs : S.Valid) (k Y Ystar budget : ℕ)
    (ht : S.total*Y ≤ budget) (xs : List (Index p d (2*k))) :
    (xs.map (D.expansions P S k Y Ystar)).sum * Ystar ≤ xs.length * (8*budget) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have hi : D.expansions P S k Y Ystar i * Ystar ≤ 8*budget := by
      unfold expansions
      split
      · split
        · rename_i ok
          exact D.screened_work P hs i Y Ystar budget ht ok
        · simp
      · simp
    rw [List.map_cons,List.sum_cons,add_mul,List.length_cons,Nat.succ_mul xs.length (8*budget)]
    omega

theorem tail_scan_budget {S : Returns E p d ell} (hd : D.Valid) (hs : S.Valid)
    (hk : 0 < k) (Y Ystar budget : ℕ) (ht : S.total*Y ≤ budget) :
    let R := D.tailChecks P S k
    let i := chooseIndex p d (2*k) R
    R.scan (order p d (2*k)) = some (i,R.atIndex i) ∧
    ∃ pre post, order p d (2*k) = pre ++ i :: post ∧
      (∀ j ∈ pre, R.attempt j = none) ∧
      pre.length + 1 ≤ (p * fieldSizeTarget p d (2*k))^2 ∧
      ((pre ++ [i]).map (D.expansions P S k Y Ystar)).sum * Ystar ≤
        (p * fieldSizeTarget p d (2*k))^2 * (8*budget) := by
  let R := D.tailChecks P S k
  let i := chooseIndex p d (2*k) R
  have hscan : R.scan (order p d (2*k)) = some (i,R.atIndex i) :=
    Checks.scan_of_pick (chooseIndex_spec (tail_sound P hd hs hk)).1
  refine ⟨hscan,?_⟩
  obtain ⟨pre,j,post,he,hj,hpre⟩ := List.findSome?_eq_some_iff.mp hscan
  rw [Checks.attempt_ok] at hj
  split at hj
  · have hji : j = i := congrArg Prod.fst (Option.some.inj hj)
    subst j
    have hl : pre.length + 1 ≤ (p * fieldSizeTarget p d (2*k))^2 := by
      apply le_trans _ (order_bound p d (2*k))
      rw [he, List.length_append,List.length_cons]
      omega
    refine ⟨pre,post,he,hpre,hl,?_⟩
    apply le_trans (D.expansion_sum P hs k Y Ystar budget ht _)
    exact Nat.mul_le_mul_right _ (by simpa using hl)
  · contradiction

end Data
end Word3.Rank
