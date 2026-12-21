import Word3.RankMinor
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement

/-!
A finite coefficient search for a modulus. We test pairs of factors instead
of polynomial division. For degree a, the candidate list and each factor
list have length p^a. No field, irreducibility, or polynomial oracle is used
in the search.
-/

namespace Word3.Rank
open Finset Polynomial

def allWords (p : ℕ) : (a : ℕ) → List (Dig p a)
  | 0 => [Fin.elim0]
  | a+1 => (List.finRange p).flatMap fun i =>
      (allWords p a).map fun v => (Fin.cons (i.val : ZMod p) v : Dig p (a+1))

theorem allWords_length (p a : ℕ) : (allWords p a).length = p^a := by
  induction a with
  | zero => simp [allWords]
  | succ a ih =>
    simp [allWords, List.length_flatMap, ih, List.sum_replicate, pow_succ']

variable {p a : ℕ} [hp : Fact p.Prime]

theorem mem_allWords (x : Dig p a) : x ∈ allWords p a := by
  induction a with
  | zero =>
    simp only [allWords,List.mem_singleton]
    exact funext fun i => i.elim0
  | succ a ih =>
    let i : Fin p := ⟨(x 0).val, ZMod.val_lt _⟩
    rw [allWords,List.mem_flatMap]
    refine ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨Fin.tail x, ih _,?_⟩⟩
    dsimp [i]
    rw [ZMod.natCast_zmod_val,Fin.cons_self_tail]

/-- Coefficient padded by zero above the vector length. -/
def atDegree (x : Dig p a) (n : ℕ) : ZMod p := if h : n < a then x ⟨n,h⟩ else 0

def convolution (x y : Dig p a) (n : ℕ) : ZMod p :=
  ∑ i : Fin a, ∑ j : Fin a, if i.val + j.val = n then x i * y j else 0

def hasProduct (b x y : Dig p a) : Bool :=
  decide (∀ n : Fin (2*a+1), (if n.val = a then 1 else 0) + atDegree b n.val =
    convolution x y n.val)

def passes (b : Dig p a) : Bool :=
  (allWords p a).all fun x => (allWords p a).all fun y => !hasProduct b x y

def modulusSearch (p a : ℕ) [Fact p.Prime] : Option (Dig p a) :=
  (allWords p a).find? passes

noncomputable def wordPoly (x : Dig p a) : (ZMod p)[X] :=
  ∑ i : Fin a, monomial i.val (x i)

noncomputable def modulus (b : Dig p a) := X^a + wordPoly b

theorem wordPoly_degree (x : Dig p a) : (wordPoly x).degree < a := by
  unfold wordPoly
  simp_rw [← C_mul_X_pow_eq_monomial]
  exact degree_sum_fin_lt _

theorem wordPoly_natDegree (ha : 0 < a) (x : Dig p a) : (wordPoly x).natDegree < a := by
  by_cases h : wordPoly x = 0
  · simpa [h] using ha
  exact (natDegree_lt_iff_degree_lt h).mpr (wordPoly_degree x)

theorem wordPoly_coeff (x : Dig p a) (n : ℕ) : (wordPoly x).coeff n = atDegree x n := by
  rw [wordPoly, finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases h : n < a
  · rw [sum_eq_single_of_mem ⟨n,h⟩ (mem_univ _)]
    · simp [atDegree,h]
    intro j _ hj
    exact ite_eq_right fun h' => hj (Fin.ext h')
  · rw [sum_eq_zero]
    · simp [atDegree,h]
    intro j _
    exact ite_eq_right (fun eq : j.val = n => h (eq ▸ j.isLt))

theorem modulus_monic (b : Dig p a) : (modulus b).Monic :=
  monic_X_pow_add (wordPoly_degree b)

theorem modulus_degree (b : Dig p a) : (modulus b).natDegree = a := by
  rw [modulus,natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact wordPoly_degree b

theorem modulus_coeff (b : Dig p a) (n : ℕ) :
    (modulus b).coeff n = (if n = a then 1 else 0) + atDegree b n := by
  rw [modulus, coeff_add, coeff_X_pow, wordPoly_coeff]

theorem product_coeff (x y : Dig p a) (n : ℕ) :
    (wordPoly x * wordPoly y).coeff n = convolution x y n := by
  simp only [wordPoly, sum_mul, mul_sum, finsetSum_coeff, monomial_mul_monomial,
    coeff_monomial, convolution]
  rw [sum_comm]

theorem hasProduct_correct (ha : 0 < a) (b x y : Dig p a) :
    hasProduct b x y = true ↔ modulus b = wordPoly x * wordPoly y := by
  rw [hasProduct,decide_eq_true_eq]
  constructor
  · intro h
    apply Polynomial.ext
    intro n
    by_cases hn : n < 2*a+1
    · rw [modulus_coeff,product_coeff]
      exact h ⟨n,hn⟩
    have h1 := wordPoly_natDegree ha x
    have h2 := wordPoly_natDegree ha y
    have h3 := natDegree_mul_le (p := wordPoly x) (q := wordPoly y)
    rw [coeff_eq_zero_of_natDegree_lt (by rw [modulus_degree]; omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]
  · intro he n
    rw [← modulus_coeff, ← product_coeff, he]

theorem wordPoly_recover {q : (ZMod p)[X]} (hq : q.natDegree < a) :
    wordPoly (fun i : Fin a => q.coeff i.val) = q := by
  apply Polynomial.ext
  intro n
  rw [wordPoly_coeff]
  by_cases h : n < a
  · simp [atDegree,h]
  · rw [coeff_eq_zero_of_natDegree_lt (p := q) (by omega)]
    simp [atDegree,h]

theorem modulus_recover {q : (ZMod p)[X]} (hq : q.Monic) (he : q.natDegree = a) :
    modulus (fun i : Fin a => q.coeff i.val) = q := by
  apply Polynomial.ext
  intro n
  rw [modulus_coeff]
  rcases lt_trichotomy n a with h|rfl|h
  · simp [atDegree,h,h.ne]
  · simpa [atDegree,he] using hq.coeff_natDegree.symm
  · rw [coeff_eq_zero_of_natDegree_lt (p := q) (by omega)]
    simp [atDegree,h.ne',not_lt.mpr h.le]

theorem passes_iff (ha : 0 < a) (b : Dig p a) :
    passes b = true ↔ Irreducible (modulus b) := by
  have hh : passes b = true ↔ ∀ x y : Dig p a, modulus b ≠ wordPoly x * wordPoly y := by
    simp only [passes,List.all_eq_true,mem_allWords,true_implies,Bool.not_eq_true',
      ← Bool.not_eq_true,hasProduct_correct ha,Ne]
  rw [hh, irreducible_iff]
  have h0 := (modulus_monic b).ne_zero
  have hd := modulus_degree b
  have prod {f g : (ZMod p)[X]} (h : modulus b = f*g) :
      f ≠ 0 ∧ g ≠ 0 ∧ a = f.natDegree + g.natDegree := by
    rw [h] at h0 hd
    obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp h0
    exact ⟨hf,hg,hd.symm.trans (natDegree_mul hf hg)⟩
  constructor
  · intro h
    refine ⟨not_isUnit_of_natDegree_pos _ (by omega),?_⟩
    intro f g he
    obtain ⟨hf,hg,hfg⟩ := prod he
    by_contra! hu
    have pf : f.natDegree ≠ 0 := fun h => hu.1 (isUnit_iff_degree_eq_zero.mpr
      (by rw [degree_eq_natDegree hf,h]; rfl))
    have pg : g.natDegree ≠ 0 := fun h => hu.2 (isUnit_iff_degree_eq_zero.mpr
      (by rw [degree_eq_natDegree hg,h]; rfl))
    rw [← wordPoly_recover (q := f) (a := a) (by omega),
        ← wordPoly_recover (q := g) (a := a) (by omega)] at he
    exact h _ _ he
  · intro h x y he
    obtain ⟨_,_,hxy⟩ := prod he
    have hx := wordPoly_natDegree ha x
    have hy := wordPoly_natDegree ha y
    rcases h.2 he with h'|h'
    · have := natDegree_eq_zero_of_isUnit h'
      omega
    · have := natDegree_eq_zero_of_isUnit h'
      omega

theorem exists_modulus (p : ℕ) [Fact p.Prime] (ha : 0 < a) :
    ∃ b : Dig p a, Irreducible (modulus b) := by
  obtain ⟨α,hα⟩ := Field.exists_primitive_element_of_finite_top (ZMod p) (GaloisField p a)
  have hi : IsIntegral (ZMod p) α := Algebra.IsIntegral.isIntegral _
  have hd := IntermediateField.adjoin.finrank hi
  rw [hα, IntermediateField.finrank_top', GaloisField.finrank p ha.ne'] at hd
  refine ⟨fun i => (minpoly (ZMod p) α).coeff i.val,?_⟩
  rw [modulus_recover (minpoly.monic hi) hd.symm]
  exact minpoly.irreducible hi

theorem modulusSearch_correct (p : ℕ) [Fact p.Prime] (ha : 0 < a) :
    ∃ b, modulusSearch p a = some b ∧ Irreducible (modulus b) := by
  cases hs : modulusSearch p a with
  | none =>
    obtain ⟨b,hb⟩ := exists_modulus p ha
    exact ((List.find?_eq_none.mp hs) b (mem_allWords b) ((passes_iff ha b).mpr hb)).elim
  | some b => exact ⟨b,rfl,(passes_iff ha b).mp (List.find?_some hs)⟩

end Word3.Rank
