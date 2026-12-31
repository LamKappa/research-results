import DD.Scale.Comparison
import DD.Scale.Layers
/-! Total cost of one level before averaging over starting offsets.
The term with the coarser label at the upper end is negative: this
is essential to paying only once for the threshold discrepancy. -/
namespace DD.Scale
open KSum Physical Finset
noncomputable section
variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {T : Finset V} {G : Network V E} {c : E → ℝ} {f g j : V → V}
    {F H : Finset E} {a b : ℝ}

def capital (G : Network V E) (c : E → ℝ) (T : Finset V) (F : Finset E)
    (a : ℝ) (f : V → V) := occupied G c F a T f - a*count T f

omit [DecidableEq E] in
theorem conversion (h : respects T f g) (a : ℝ) :
    ∑ y ∈ T.image g, ((size (bucket T g y) f:ℝ)-1)*a =
      a*(count T f-count T g) := by
  have e : (∑ y ∈ T.image g, (size (bucket T g y) f:ℝ)) = size T f := by
    exact_mod_cast mass T f g h
  rw [← sum_mul,sum_sub_distrib,e,sum_const,nsmul_eq_mul]
  unfold count size;ring

theorem total (s : Band G c H T f g a b) (k : F ⊆ H) (q : Level G c T F b j) (ne : T.Nonempty) :
    ∑ y ∈ T.image g, comparisonCost G c T F a b f j (bucket T g y) ≤
      capital G c T F b g - capital G c T F a f + b*count T j := by
  have e : respects T f g := fun _ _ _ _ p => s.small.factor s.big (Subset.refl _) s.order.le p
  have h : respects T j g := fun _ _ _ _ p => q.factor s.big k le_rfl p
  unfold comparisonCost
  rw [sum_add_distrib,sum_add_distrib,difference_sum s.nn s.small s.big k s.order.le,
    conversion e,conversion h,capital,capital]
  have pos : 0 ≤ count T g := sub_nonneg.mpr (by exact_mod_cast size_ge ne g)
  linarith only [mul_nonneg s.low pos]

theorem floor_price (p : ∀ i, 0 ≤ c i) (s : F ⊆ H) (n : 0 ≤ a)
    (k : Level G c T H a f) (q : Level G c T F a j) :
    -(a*count T j) ≤ capital G c T F a f := by
  have h : (size T f:ℝ) ≤ size T j := by
    exact_mod_cast coarser (T:=T) (f:=j) (g:=f) (fun _ _ _ _ v => q.factor k s le_rfl v)
  have x := mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) n
  rw [capital,occupied,count,count]
  linarith only [x,price_nn p (pool G c F a T f)]

theorem roof_price (p : ∀ i, 0 ≤ c i) (ne : T.Nonempty) (n : 0 ≤ a) (f : V → V) :
    capital G c T F a f ≤ bill c F := by
  have h : (1:ℝ) ≤ size T f := by exact_mod_cast size_ge ne f
  exact (sub_le_self _ (mul_nonneg n (sub_nonneg.mpr h))).trans
    (price_mono p (paid_sub ..))
end
end DD.Scale
