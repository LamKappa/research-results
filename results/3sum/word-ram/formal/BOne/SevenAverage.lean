import BOne.SevenRates
import Word3.OrbitMatrix

/-! Fixed-histogram comparison specialized to B1, adapted from the
project's W1 OrbitEstimate and OrbitMask. The same-label estimate uses
four different rates. No uniform upper bound on each family is substituted
for the product with its actual multiplicities. -/
noncomputable section
set_option autoImplicit false
namespace BOne.Seven
open Finset Word3.Orbit
open scoped BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

abbrev Draw (I : Type) [Fintype I] (k : ℕ) := Assignments I (counts k)

def maskSet (u : I → Finset S) :=
  univ.filter (fun p : I × S => p.2 ∈ u p.1)
def source (x : Draw I k) := maskSet (cells ∘ x.val)
def turned (x : Draw I k) (r : I → S) :=
  maskSet fun i => shift (r i) (cells (x.val i))
def crossings (x y : Draw I k) (r : I → S) := ∑ i, cross (x.val i) (y.val i) (r i)

omit [DecidableEq I] in
theorem maskSet_card (u : I → Finset S) :
    (maskSet u).card = ∑ i, (u i).card := by
  unfold maskSet
  rw [card_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  simp

omit [DecidableEq I] in
theorem count_source (x : Draw I k) : (source x).card = size*k := by
  rw [source,maskSet_card]
  change (∑ i, (cells (x.val i)).card) = _
  rw [hist_weight x.val (fun a => (cells a).card),x.property]
  exact sources k

theorem count_crossings (x y : Draw I k) (r : I → S) :
    (source y \ turned x r).card = crossings x y r := by
  let u := fun i => cells (y.val i) \ shift (r i) (cells (x.val i))
  have h : source y \ turned x r = maskSet u := by
    ext z
    simp [source,turned,maskSet,u]
  rw [h,maskSet_card]
  exact sum_congr rfl fun _ _ => cross_dist ..

def budget (v u : Bool) (k : ℕ) : ℝ := ((2:ℝ)^exponent v u)^(21*k)
theorem budget_pos (v u : Bool) (k : ℕ) : 0 < budget v u k :=
  pow_pos (zpow_pos (by norm_num) _) _

theorem same_bound (x : Draw I k) (p : Bool) :
    (𝔼 r : I → S, base p ^ crossings x x r) ≤ budget true p k := by
  have he := avg_prod (fun (i : I) (t : S) => base p ^ cross (x.val i) (x.val i) t)
  simp only [prod_pow_eq_pow_sum,same_avg] at he
  unfold crossings
  rw [he,hist_prod x.val (fun a => rate true p a.1),x.property]
  exact product_bound true p k

theorem different [Nonempty I] (hk : 0 < k) (hN : Fintype.card I = width*k)
    (x : Draw I k) (r : I → S)
    (a : ℝ) (ha : 0 ≤ a) (u : Pattern → ℕ) (hu : ∀ i, 0 < u i)
    (b : Pattern → ℝ) (hb : ∀ i v,
      (∑ j : Pattern, (per j.1 : ℝ) * a^cross i j v * u j) ≤ width * b i * (u i:ℝ)) :
    (𝔼 t : Draw I k, a ^ crossings x t r) ≤
      ((Fintype.card I:ℝ)+1)^56 * ∏ i, b i ^ counts k i := by
  classical
  let L (g : I) (j : Pattern) := a ^ cross (x.val g) j (r g) * (u j : ℝ)
  let U (g : I) := b (x.val g) * (u (x.val g):ℝ)
  have hL (g : I) (j : Pattern) : 0 ≤ L g j := by unfold L; positivity
  have hU (g : I) : ∑ j, (counts k j : ℝ) * L g j ≤ (Fintype.card I:ℝ) * U g := by
    rw [hN]
    have h := mul_le_mul_of_nonneg_left (hb (x.val g) (r g)) (Nat.cast_nonneg k)
    rw [mul_sum] at h
    apply le_trans _ (h.trans_eq ?_)
    · apply le_of_eq
      apply sum_congr rfl
      intro i _
      unfold counts L
      push_cast
      ring
    · unfold U
      push_cast
      ring
  let W := ∏ i, (u i : ℝ) ^ counts k i
  have hw : 0 < W := prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (hu i)) _
  have hh := histogram_expect (counts k) ((count_sum k).trans hN.symm)
    (count_pos hk) L hL U hU
  have h1 (t : Draw I k) : (∏ g, L g (t.val g)) = a ^ crossings x t r * W := by
    unfold L
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,hist_prod t.val (fun i => (u i:ℝ)),t.property]
    rfl
  have h2 : (∏ g, U g) = (∏ i, b i ^ counts k i) * W := by
    unfold U
    rw [prod_mul_distrib,hist_prod x.val b,hist_prod x.val (fun i => (u i:ℝ)),x.property]
  rw [avg_congr h1,←expect_mul,h2,masks,←mul_assoc] at hh
  exact (mul_le_mul_iff_left₀ hw).mp hh

theorem changed_bound [Nonempty I] (hk : 0 < k) (hN : Fintype.card I = width*k)
    (x : Draw I k) (r : I → S) (p : Bool) :
    (𝔼 t : Draw I k, base p ^ crossings x t r) ≤
      ((Fintype.card I:ℝ)+1)^56 * budget false p k :=
  (different hk hN x r _ (base_pos p).le (fun i => tilt p i.1) (fun _ => tilt_pos ..)
    (fun i => rate false p i.1) (fun i v => (changed_avg p i v).le)).trans
    (mul_le_mul_of_nonneg_left (product_bound false p k) (by positivity))

end BOne.Seven
