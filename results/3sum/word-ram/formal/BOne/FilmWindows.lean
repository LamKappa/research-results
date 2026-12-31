import BOne.FilmCuts
import BOne.FilmBlocks
import BOne.FilmLead

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! A family of disjoint grade intervals yields a direct sum of
products of two independent univariate multiplications. -/
variable {I J K : Type} [Fintype I] [Fintype J] [LinearOrder J] [Field K]
variable (B D M : J → I → ℕ)

abbrev Wide (s : Option I) := Σ j, SitePair (D j) (M j) s
def index (s : Option I) (x : Wide D M s) := x.1
def deg (s : Option I) (x : Wide D M s) := x.2.1.val
def level (s : Option I) (x : Wide D M s) := length (B x.1) s + x.2.2.val

def Spaced : Prop := ∀ i j k, j < k → B j i + M j i ≤ B k i

omit [Fintype J] in
theorem ordered (h : Spaced B M) : Ordered (index D M) (level B D M) B := by
  rintro l i ⟨j,y⟩
  change l ≤ j ↔ B l i ≤ B j i + y.2.val
  have hy : y.2.val < M j i := y.2.isLt
  rcases lt_trichotomy l j with hl|he|hj
  · exact iff_of_true hl.le (by have := h i l j hl;omega)
  · subst l;simp
  exact iff_of_false hj.not_ge (by have := h i j l hj;omega)

def tiles (K : Type) [Field K] (x : ∀ i, Wide D M i) :=
  grade (tags (index D M) (level B D M) B) (clean K (deg D M) (level B D M)) x

variable [DecidableEq I] [Nonempty I]
omit [LinearOrder J] [Fintype J] in
theorem aligned (j : J) (x : ∀ s, SitePair (D j) (M j) s) :
    clean K (deg D M) (level B D M) (fun i => ⟨j,x i⟩) =
      (pairs (D j) (M j) K).coeff x := by
  rw [pairs_coeff]
  unfold clean
  congr 1
  simp only [level,deg,length,sum_add_distrib,Nat.add_right_inj,extend]
  apply propext
  symm
  rw [Prod.ext_iff,Fin.ext_iff,Fin.ext_iff]

theorem aligned_sum (h : Spaced B M) :
    (∑ j, polynomial K (D j)*polynomial K (M j)) ≤ Profile.array (tiles B D M K) := by
  simp_rw [←pairs_value]
  have rule (x : ∀ i, Wide D M i) (hx : clean K (deg D M) (level B D M) x ≠ 0) :=
    (cut_rule _ _ _ (ordered B D M h) x (show (∑ i,level B D M (some i) (x (some i))) =
      level B D M none (x none) by
        unfold clean at hx
        split at hx
        · exact ‹_ ∧ _›.2
        exact False.elim (hx rfl))).2
  refine blocks (fun j => pairs (D j) (M j) K) _ (index D M) ?_
    (fun j _ x => ⟨j,x⟩) (fun _ _ _ => rfl) ?_ _
  · intro x hx u v
    unfold tiles grade at hx
    split at hx
    · rename_i he
      have q := (rule x hx).mp he
      exact (q u).trans (q v).symm
    exact False.elim (hx rfl)
  · intro j x
    change (∀ s, SitePair (D j) (M j) s) at x
    rw [←aligned (K:=K) B D M j x]
    unfold tiles grade
    by_cases hc : clean K (deg D M) (level B D M) (fun i => ⟨j,x i⟩) = 0
    · simp [hc]
    exact (ite_eq_left ((rule _ hc).mpr (fun i => rfl))).symm

theorem finite [Infinite K] (f : Tensor K (Option I) →+* NNReal) (hf : Monotone f)
    {L R : I → ℕ} (h : Spaced B M) (hL : ∀ j i, B j i + M j i ≤ L i)
    (hR : ∀ j i, B j i + M j i ≤ R i)
    (hD : ∀ j i, D j i + 2*(B j i + M j i) ≤ L i + R i) :
    ∑ j, f (polynomial K (D j)) * f (polynomial K (M j)) ≤
      f (polynomial K L) * f (polynomial K R) := by
  have ht := hf (aligned_sum (K:=K) B D M h)
  rw [map_sum] at ht
  have hq : ∑ j, f (polynomial K (D j))*f (polynomial K (M j)) ≤
      f (Profile.array (tiles B D M K)) :=
    le_trans (le_of_eq (sum_congr rfl fun j _ => (f.map_mul _ _).symm)) ht
  apply hq.trans
  have hs := ordered B D M h
  unfold tiles
  refine (grade_price f hf _ _ ?_).trans ?_
  · intro x hx
    unfold clean at hx
    split at hx
    · exact (cut_rule _ _ _ hs x ‹_ ∧ _›.2).1
    exact False.elim (hx rfl)
  refine leading f hf _ _ ?_ ?_ ?_
  · rintro i ⟨j,y⟩
    exact lt_of_lt_of_le (Nat.add_lt_add_left (show y.2.val < M j i from y.2.isLt) _) (hL j i)
  · rintro i ⟨j,y⟩
    exact lt_of_lt_of_le (Nat.add_lt_add_left (show y.2.val < M j i from y.2.isLt) _) (hR j i)
  rintro i ⟨j,y⟩
  change y.1.val + 2*(B j i+y.2.val) + 1 < _
  have h1 : y.1.val < D j i := y.1.isLt
  have h2 : y.2.val < M j i := y.2.isLt
  have := hD j i
  omega

end BOne.Filtration
