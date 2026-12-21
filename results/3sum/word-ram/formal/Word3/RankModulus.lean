import Word3.RankDegree

/-! The bounded integer factor-pair search has the same first success
as the vector implementation used by the small-bias proof. -/

namespace Word3.Rank.Packed
open Finset Scalar
variable {p a : ℕ} [hp : Fact p.Prime]

def productCoeff (p a u v n : ℕ) : ℕ :=
  ∑ i ∈ range a, ∑ j ∈ range a, if i+j = n then digit p a u i * digit p a v j else 0

def productTest (p a b u v : ℕ) : Bool :=
  (List.range (2*a+1)).all fun n =>
    decide (((if n = a then 1 else 0) + digit p a b n) % p = productCoeff p a u v n % p)

def acceptable (p a b : ℕ) : Bool :=
  (List.range (p^a)).all fun u => (List.range (p^a)).all fun v => !productTest p a b u v

def search (p a : ℕ) := firstOr (p^a) (p^a) (acceptable p a)

theorem cast_digit (a b n : ℕ) : (digit p a b n : ZMod p) = atDegree (unpack p a b) n := by
  rw [← digit_all,ZMod.natCast_zmod_val]

theorem cast_product (a u v n : ℕ) :
    (productCoeff p a u v n : ZMod p) = convolution (unpack p a u) (unpack p a v) n := by
  simp only [productCoeff,Finset.sum_range,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_mul,
    convolution,unpack]

theorem productTest_eq (a b u v : ℕ) :
    productTest p a b u v = hasProduct (unpack p a b) (unpack p a u) (unpack p a v) := by
  apply Bool.eq_iff_iff.mpr
  rw [productTest,List.all_eq_true,hasProduct,decide_eq_true_eq]
  simp only [List.mem_range,decide_eq_true_eq, ← ZMod.natCast_eq_natCast_iff', Nat.cast_add,
    Nat.cast_ite,Nat.cast_zero,Nat.cast_one,cast_digit,cast_product]
  exact ⟨fun h i => h i.val i.isLt,fun h i hi => h ⟨i,hi⟩⟩

theorem acceptable_eq (a b : ℕ) : acceptable p a b = passes (unpack p a b) := by
  simp only [acceptable,passes,allWords_numeric,List.all_map,Function.comp_def,productTest_eq]

theorem search_spec (p : ℕ) [Fact p.Prime] (ha : 0 < a) :
    search p a < p^a ∧ modulusSearch p a = some (unpack p a (search p a)) ∧
      Irreducible (modulus (unpack p a (search p a))) := by
  have hm : modulusSearch p a =
      ((List.range (p^a)).find? (acceptable p a)).map (unpack p a) := by
    rw [modulusSearch,allWords_numeric,List.find?_map]
    congr 2
    exact funext fun i => (acceptable_eq a i).symm
  obtain ⟨b,hb,hb'⟩ := modulusSearch_correct p ha
  have h := hm.symm.trans hb
  obtain ⟨i,hi,he⟩ := Option.map_eq_some_iff.mp h
  have hs : search p a = i := by rw [search,firstOr,hi];rfl
  rw [hs,he]
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hi),hb,hb'⟩

theorem selected_eq (p d K : ℕ) [Fact p.Prime] :
    unpack p (extensionDegree p d K) (search p (extensionDegree p d K)) = selectedModulus p d K := by
  rw [selectedModulus,(search_spec p (degree_pos p d K)).2.1]
  rfl

end Word3.Rank.Packed
