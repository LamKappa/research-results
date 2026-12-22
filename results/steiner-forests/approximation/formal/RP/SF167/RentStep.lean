import RP.SF167.Augment
import RP.SF167.TreeOffer
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}

variable {t : ℚ}

def payNow (t : ℚ) (S : Finset V) (p : V → ℚ) (v : V) :=
  p v + if v ∈ S then 2*t else 0

omit [Fintype V] in
theorem peak_pay (ht : 0 ≤ t) (hp : ∀ x, 0 ≤ p x) (hz : ∀ x ∉ S, p x = 0)
    (U : Finset V) : peak (payNow t S p) U =
      peak p U + if (S ∩ U).Nonempty then 2*t else 0 := by
  split
  next hn =>
    obtain ⟨x,hx,he⟩ := peak_owner hp hn
    have hm : peak p U ≤ p x := by
      apply peak_le (hp _)
      intro v hv
      by_cases hh : v ∈ S
      · rw [he]
        exact le_peak _ (mem_inter.mpr ⟨hh,hv⟩)
      rw [hz _ hh]; exact hp _
    apply le_antisymm
    · apply peak_le (by linarith [peak_nn p U])
      intro y hy
      unfold payNow
      split <;> linarith only [ht,le_peak p hy]
    · obtain ⟨hs,hu⟩ := mem_inter.mp hx
      have h1 := le_peak (payNow t S p) hu
      rw [payNow,ite_eq_left hs] at h1
      exact (add_le_add hm le_rfl).trans h1
  next hn =>
    rw [add_zero]
    apply peak_congr
    intro x hx
    have h : x ∉ S := fun he => hn ⟨x,mem_inter.mpr ⟨he,hx⟩⟩
    simp [payNow,h]

theorem rent_pay (ht : 0 ≤ t) (hp : ∀ x, 0 ≤ p x) (hz : ∀ x ∉ S, p x = 0)
    (F : Finset E) :
    g.rent F (payNow t S p) = g.rent F p + 2*t*(g.spread F S:ℚ) := by
  unfold rent
  rw [sum_congr rfl (fun U _ => peak_pay ht hp hz U),
    sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,g.spread_load,mul_comm _ (2*t)]

theorem rent_empty (p : V → ℚ) (hp : ∀ x, 0 ≤ p x) : g.rent ∅ p = ∑ x, p x := by
  have hi : g.independent ∅ univ := by
    intro x _ y _ h
    by_contra hne
    have he := g.walk_const h (l:=tag {x}) (by simp [closed])
    simp [tag,Ne.symm hne] at he
  obtain ⟨B,_,he⟩ := g.rent_selected ∅ hp
  exact le_antisymm (he.trans_le (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => hp _))) (g.rent_caps p hi)

theorem rent_zero (F : Finset E) : g.rent F (fun _ => 0) = 0 := by
  obtain ⟨B,_,he⟩ := g.rent_selected F (p:=fun _ => 0) (by simp)
  simpa using he

end
end R67.Net
