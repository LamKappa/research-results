import Word3.RankReadScores

/-! Exact replacement of the expensive mathematical scores by grouped
quantities. Only candidates passing both screens need a correct batched C
table. In particular, the order of the first successful row is preserved. -/

namespace Word3.Rank
open Finset

variable {M A E : Type} {p d h l k ell : ℕ} [hp : Fact p.Prime]

namespace Checks

def observe (R : Checks M) (a b c : M → ℕ) : Checks M :=
  ⟨{R.first with value := a},{R.second with value := b},{R.third with value := c}⟩

def Reached (R : Checks M) (i : M) : Prop := R.first.Pass i ∧ R.second.Pass i

theorem check_equal (R : Checks M) (a b c : M → ℕ) (i : M)
    (ha : a i = R.first.value i) (hb : R.first.Pass i → b i = R.second.value i)
    (hc : R.Reached i → c i = R.third.value i) :
    Test.check (R.observe a b c).first (R.observe a b c).second (R.observe a b c).third i =
    Test.check R.first R.second R.third i := by
  by_cases h₁ : R.first.Pass i
  · by_cases h₂ : R.second.Pass i
    · have e := hc ⟨h₁,h₂⟩
      simp only [Test.check,observe,Test.Pass,ha,hb h₁,e]
    · have bad : ¬R.second.value i * R.second.denominator ≤
          8 * R.second.gain * R.second.before := h₂
      simp only [Test.check,observe,Test.Pass,ha,hb h₁,bad,↓reduceIte]
  · have bad : ¬R.first.value i * R.first.denominator ≤ 8 * R.first.gain * R.first.before := h₁
    simp only [Test.check,observe,Test.Pass,ha,bad,↓reduceIte]

theorem pick_equal (R : Checks M) (a b c : M → ℕ) (order : List M)
    (ha : ∀ i, a i = R.first.value i)
    (hb : ∀ i, R.first.Pass i → b i = R.second.value i)
    (hc : ∀ i, R.Reached i → c i = R.third.value i) :
    Test.pick (R.observe a b c).first (R.observe a b c).second (R.observe a b c).third order =
    Test.pick R.first R.second R.third order :=
  List.find?_congr fun i _ => R.check_equal a b c i (ha i) (hb i) (hc i)

theorem row_equal (K : ℕ) (R : Checks (Index p d K)) (a b c : Index p d K → ℕ)
    (ha : ∀ i, a i = R.first.value i)
    (hb : ∀ i, R.first.Pass i → b i = R.second.value i)
    (hc : ∀ i, R.Reached i → c i = R.third.value i) :
    chooseRow p d K (R.observe a b c) = chooseRow p d K R := by
  unfold chooseRow chooseIndex
  rw [R.pick_equal a b c _ ha hb hc]

end Checks

namespace Data
variable (D : Data A p d) (P : Plan p d h l)

def byLengths : ℕ :=
  collisionHistogram D.left (P.full ∘ D.x) + collisionHistogram D.right (P.full ∘ D.y)

def byTypes (k : ℕ) : ℕ :=
  bHistogram D.left D.x (P.full ∘ D.x) k + bHistogram D.right D.y (P.full ∘ D.y) k +
    bHistogram D.target D.z (P.full ∘ D.z) k

def directHistogram (Q : Plan p d h 0) (k : ℕ) : Histogram A p d k h :=
  fun c e z t =>
    (fiber (fiber D.left (Q.high ∘ D.x) e) (project z ∘ D.x) t.1).card *
    (fiber (fiber D.right (Q.high ∘ D.y) (Q.high (D.z c) - e)) (project z ∘ D.y) t.2).card

theorem byTypes_eq (hk : 0 < k) : D.byTypes P k = D.bucket P k := by
  simp only [byTypes,bucket,bScore_histogram _ _ _ hk]

theorem direct_eq (Q : Plan p d h 0) (hk : 0 < k) :
    D.assemble (D.directHistogram Q k) = D.cert Q k := by
  rw [← D.assemble_eq_cert Q hk]
  apply congrArg D.assemble
  funext c e z t
  exact (D.high_histogram Q c e z t).symm

variable [DecidableEq A]

theorem byLengths_eq : D.byLengths P = D.collision P := by
  simp only [byLengths,collision,aScore_histogram]

/-- The high branch is completely evaluable from ordinary source counts. -/
def highGrouped (Q : Plan p d h 0) (k : ℕ) : Plan p d (h+1) 0 :=
  let next := fun i => Q.highStep (menu p d (2*k) i)
  let checks := (D.highChecks Q k).observe (fun i => D.byLengths (next i))
    (fun i => D.byTypes (next i) k)
    (fun i => D.assemble (D.directHistogram (next i) k))
  Q.highStep (chooseRow p d (2*k) checks)

theorem highGrouped_eq (Q : Plan p d h 0) (hk : 0 < k) :
    D.highGrouped Q k = D.highNext Q k := by
  unfold highGrouped highNext
  apply congrArg Q.highStep
  apply Checks.row_equal
  · exact fun _ => D.byLengths_eq _
  · exact fun _ _ => D.byTypes_eq _ hk
  · exact fun _ _ => D.direct_eq _ hk

def middleGrouped (k : ℕ) (hist : Index p d (2*k) → Histogram A p d k h) :
    Plan p d h (l+1) :=
  let next := fun i => P.lowStep (menu p d (2*k) i)
  let checks := (D.middleChecks P k).observe (fun i => D.byLengths (next i))
    (fun i => D.byTypes (next i) k) (fun i => D.assemble (hist i))
  P.lowStep (chooseRow p d (2*k) checks)

theorem middleGrouped_eq (hk : 0 < k) (hist : Index p d (2*k) → Histogram A p d k h)
    (read : ∀ i, (D.middleChecks P k).Reached i → ∀ c ∈ D.target, ∀ e z t,
      (hist i c e z t : ℤ) = D.weighted (P.lowStep (menu p d (2*k) i)) c e
        (indicator D.x z t.1) (indicator D.y z t.2)) :
    D.middleGrouped P k hist = D.middleNext P k := by
  unfold middleGrouped middleNext
  apply congrArg P.lowStep
  apply Checks.row_equal
  · exact fun _ => D.byLengths_eq _
  · exact fun _ _ => D.byTypes_eq _ hk
  · exact fun i hi => D.assemble_of_readout _ hk (read i hi)

def tailGroupedRow (S : Returns E p d ell) (k : ℕ)
    (W : Index p d (2*k) → Fin (ell+1) → ℕ)
    (hist : Index p d (2*k) → Histogram A p d k h) : Row p d :=
  let next := fun i => P.lowStep (menu p d (2*k) i)
  let checks := (D.tailChecks P S k).observe (fun i => D.byLengths (next i))
    (fun i => ∑ j, W i j * 2^(ell-j.val)) (fun i => D.assemble (hist i))
  chooseRow p d (2*k) checks

theorem tailGroupedRow_eq (S : Returns E p d ell) (hk : 0 < k)
    (W : Index p d (2*k) → Fin (ell+1) → ℕ)
    (hist : Index p d (2*k) → Histogram A p d k h)
    (counts : ∀ i, (D.tailChecks P S k).first.Pass i → ∀ j,
      W i j = (S.trial (menu p d (2*k) i)).count j)
    (read : ∀ i, (D.tailChecks P S k).Reached i → ∀ c ∈ D.target, ∀ e z t,
      (hist i c e z t : ℤ) = D.weighted (P.lowStep (menu p d (2*k) i)) c e
        (indicator D.x z t.1) (indicator D.y z t.2)) :
    D.tailGroupedRow P S k W hist = chooseRow p d (2*k) (D.tailChecks P S k) := by
  unfold tailGroupedRow
  apply Checks.row_equal
  · exact fun _ => D.byLengths_eq _
  · intro i hi
    simp_rw [counts i hi]
    exact (Returns.total_by_level _).symm
  · exact fun i hi => D.assemble_of_readout _ hk (read i hi)

end Data
end Word3.Rank
