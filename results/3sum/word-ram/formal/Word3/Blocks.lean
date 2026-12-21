import Word3.Scalar

/-! Block products preserve exactly address validity, ordinary digit
matches and binary shift corrections. -/
noncomputable section
namespace Word3.Blocks
open Contraction Transform
variable {I D S E W H A B C : Type}
  [Fintype I] [DecidableEq I] [Fintype D] [Fintype S] [Fintype E] [Fintype W]
  [DecidableEq D] [DecidableEq S] {plus : D → D → D} {merge : S → S → S}

def aux (T : Aux H C A B S D) :
    Aux (I → H) (I → C) (I → A) (I → B) (I → S) (I → D) :=
  fun h o a b s d => ∏ i, T (h i) (o i) (a i) (b i) (s i) (d i)

abbrev L (H A E : Type) := H × A × E

def unzip {H A E : Type} : (I → L H A E) ≃ L (I → H) (I → A) (I → E) :=
  ⟨fun u => (fun i => (u i).1, fun i => (u i).2.1, fun i => (u i).2.2),
    fun v i => (v.1 i,v.2.1 i,v.2.2 i),fun _ => rfl, fun _ => rfl⟩

omit [DecidableEq D] [DecidableEq S] in
theorem product_pair (f : I → S → D → ℚ) :
    (∑ s : I → S, ∑ d : I → D, ∏ i, f i (s i) (d i)) =
      ∏ i, ∑ s, ∑ d, f i s d := by
  rw [Fintype.prod_sum (fun i s => ∑ d, f i s d)]
  exact Finset.sum_congr rfl fun s _ => (Fintype.prod_sum (fun i d => f i (s i) d)).symm

theorem scalar_tensor (K : Kernel D E plus) (Q : Kernel S W merge)
    (T : I → S → D → ℚ) (w : I → W) (e : I → E) :
    scalar (K.power I) (Q.power I) (fun a b => ∏ i, T i (a i) (b i)) w e =
      ∏ i, scalar K Q (T i) (w i) (e i) := by
  unfold scalar
  simp only [Kernel.power, ← Finset.prod_mul_distrib]
  exact product_pair (fun i a b => T i a b * Q.input (w i) a * K.out b (e i))

variable [DecidableEq H] [DecidableEq E] [DecidableEq W]

omit [DecidableEq I] in
theorem test_product (p : I → Prop) [DecidablePred p] (f : I → ℚ) :
    (∏ i, if p i then f i else 0) = (if ∀ i, p i then ∏ i, f i else 0) := by
  by_cases h : ∀ i, p i
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem entry_product (K : Kernel D E plus) (Q : Kernel S W merge) (T : Aux H C A B S D)
    (u : I → L H A E) (v : I → L H C W) (w : I → L B E W) :
    (∏ i, entry K Q T (u i) (v i) (w i)) =
    entry (K.power I) (Q.power I) (aux T) (unzip u) (unzip v) (unzip w) := by
  simp only [entry,test_product,unzip,Equiv.coe_fn_mk,funext_iff,forall_and]
  split
  · exact (scalar_tensor K Q
      (fun i => T (v i).1 (v i).2.1 (u i).2.1 (w i).1) (fun i => (v i).2.2)
      (fun i => (u i).2.2)).symm
  · rfl

end Word3.Blocks
