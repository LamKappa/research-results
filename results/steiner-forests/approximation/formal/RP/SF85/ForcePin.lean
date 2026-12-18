import RP.SF85.FindGain
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [QCode V] [QCode E] [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

open ForestDP Anchored
namespace Collection
variable {z : V → V} {c : ℚ}


def boost (F : Finset E) (p : V → ℚ) (x v : V) :=
  p v + if v=x then 1 + g.bill F else 0

omit [Fintype V] [DecidableEq E] in
omit [QCode V] [QCode E] in
theorem boost_nn (hp : ∀ v, 0 ≤ p v) (F : Finset E) (x v : V) :
    0 ≤ boost g F p x v := by
  refine add_nonneg (hp _) ?_
  split
  · exact add_nonneg zero_le_one (g.bill_nn _)
  exact le_rfl

omit [QCode V] [QCode E] in
theorem net_boost (F T : Finset E) (a x : V) (p : V → ℚ) :
    netCost g T a (boost g F p x) = netCost g T a p -
      if g.walk T x a then 1+g.bill F else 0 := by
  unfold netCost boost
  simp only [sum_add_distrib,sum_ite_eq',g.in_block,sub_add_eq_sub_sub]

omit [QCode V] [QCode E] in
theorem boosted (hp : ∀ v, 0 ≤ p v) (hw : g.walk F x a)
    (h : Best g F a (boost g F p x) H) :
    g.walk H x a ∧ ∀ T ⊆ F, g.walk T x a → netCost g H a p ≤ netCost g T a p := by
  have hx : g.walk H x a := by
    by_contra hn
    have hh := compare g h (Subset.refl _)
    rw [net_boost,net_boost,ite_eq_right hn,ite_eq_left hw] at hh
    have hs : g.block H a ⊆ g.block F a :=
      fun _ h1 => g.in_block.mpr (g.lift_walk (g.in_block.mp h1) h.sub)
    have hc := sum_le_sum_of_subset_of_nonneg (f:=p) hs (fun _ _ _ => hp _)
    unfold netCost at hh
    linarith only [hh,hc,g.bill_nn H]
  refine ⟨hx,?_⟩
  intro T ht h'
  have hh := compare g h ht
  rw [net_boost,net_boost,ite_eq_left hx,ite_eq_left h'] at hh
  linarith only [hh]

def through (F : Finset E) (p : V → ℚ) (a x : V) :=
  tree g F a (boost g F p x)

theorem through_ok (hf : g.forest F) (hp : ∀ v, 0 ≤ p v) (hw : g.walk F x a) :
    let H := through g F p a x
    H ⊆ F ∧ g.walk H x a ∧ ∀ T ⊆ F, g.walk T x a → netCost g H a p ≤ netCost g T a p := by
  have hh := best g hf a (boost_nn g hp F x)
  exact ⟨hh.sub,boosted g hp hw hh⟩

def prize (A : Finset V) (p : V → ℚ) (v : V) :=
  if v ∈ A then (1-Δ)*p v else 0

omit [Fintype V] in
omit [QCode V] in
theorem prize_nn (hp : ∀ v, 0 ≤ p v) (A : Finset V) (v : V) :
    0 ≤ prize A p v := by
  unfold prize
  split
  · exact mul_nonneg (by norm_num [Δ]) (hp _)
  exact le_rfl

omit [QCode V] [QCode E] in
theorem net_prize (T : Finset E) (a : V) (A : Finset V) (p : V → ℚ) :
    netCost g T a (prize A p) = Band.net p (g.block T a ∩ A) (g.bill T) := by
  unfold netCost prize Band.net Band.value
  rw [sum_ite_mem,mul_sum]
end Collection
end
end R85.Net

