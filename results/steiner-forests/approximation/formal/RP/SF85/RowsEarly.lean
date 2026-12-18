import RP.SF85.SmallHead
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}
omit [Fintype D] in
theorem width_named (g : Net V E D) (r : Era V E) (R : Finset D)
    {X : Finset (Finset V)}
    (hx : ∀ U ∈ X,U ∈ g.active r.old ∧ ∃ d ∈ R,word g U d ≠ 0) :
    X.card ≤ 2*R.card := by
  have hs : X ⊆ R.biUnion (positions g r) := by
    intro U hu
    obtain ⟨hu',d,hd,ht⟩ := hx U hu
    exact mem_biUnion.mpr ⟨d,hd,((on_row hu').mp ht).2⟩
  exact (card_le_card hs).trans ((card_biUnion_le_card_mul _ _ 2
    (fun _ _ => card_le_two ..)).trans_eq (Nat.mul_comm _ _))

theorem funded_prefix (hc : ActualClock g P F h Y T) (hs : 0≤s)
    (hp : b ⊆ g.labels P h)
    (hb : ∀ i ∈ b,∃ d ∈ R,i d ≠ 0)
    (ht : ∀ r ∈ T,∀ U ∈ g.active r.old,word g U ∈ b → r.finish ≤ s) :
    (∑ i ∈ b,g.publicTime P h i) ≤ 2*(R.card:ℚ)*s := by
  let f : Mask D → ℚ := fun i => if i ∈ b then 1 else 0
  have he := label_bill hc f
  have hz : (g.labels P h).filter (fun i => i ∈ b)=b := by
    ext i
    exact mem_filter.trans ⟨And.right,fun h => ⟨hp h,h⟩⟩
  simp only [f,ite_mul,one_mul,zero_mul,←sum_filter,hz] at he
  rw [←he]
  apply le_trans _ (mul_le_mul_of_nonneg_left (time_prefix hc hs) (by positivity))
  rw [sum_filter,mul_sum]
  apply sum_le_sum
  intro r hr
  let X := (g.active r.old).filter fun U => word g U ∈ b
  have sub : ∀ U ∈ X,U ∈ g.active r.old ∧ ∃ d ∈ R,word g U d ≠ 0 := by
    intro U hu
    have := mem_filter.mp hu
    exact ⟨this.1,hb _ this.2⟩
  simp only [ite_mul,one_mul,zero_mul,←sum_filter]
  change (∑ _ ∈ X,r.len) ≤ _
  rw [sum_const,nsmul_eq_mul]
  split
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast width_named g r R sub) r.pos.le
  next h =>
    have hh : X=∅ := eq_empty_of_forall_notMem fun U hu =>
      h (ht r hr U (mem_filter.mp hu).1 (mem_filter.mp hu).2)
    simp [hh]

variable [tune : Precision]
namespace Scene
variable (a : Scene g P F h Y T)
def previous (J : Finset V) := ∑ r ∈ T with a.cap J < count g P F r J,r.len
theorem previous_nn (J : Finset V) : 0 ≤ a.previous J := sum_nonneg fun r _ => r.pos.le
theorem previous_sum (J : Finset V) :
    a.cap J*a.previous J=charge g P F T J (a.cap J) := by
  simp only [previous,charge,sum_filter,mul_sum,mul_ite,mul_zero]

theorem early_size (hj : J ∈ owners g P F i) (h0 : ¬ timely g P F T a.cap J i) :
    g.publicTime P h i ≤ 2*a.previous J := by
  obtain ⟨d,hd,_⟩ := owner_iff.mp hj
  rw [use_time a.clock,previous,sum_filter,mul_sum]
  apply sum_le_sum
  intro r hr
  split
  · exact mul_le_mul_of_nonneg_right (at_most g r hd) r.pos.le
  next hn =>
    have he : showing g r i = ∅ := by
      apply eq_empty_of_forall_notMem
      intro U hu
      obtain ⟨hu,hz⟩ := mem_filter.mp hu
      exact h0 ⟨r,hr,U,hu,hz,le_of_not_gt hn⟩
    simp [events,he]

theorem early_mass (hk : a.known i)
    (hj : j ∈ Parcel.rights g P h i) (h0 : ¬ timely g P F T a.cap J j)
    (hJ : J ∈ owners g P F j) :
    g.lastVisit P h j ≤ 2*periods*a.previous J := by
  have ht : j ∈ Badge.displayed g P h periods := by
    have ne : j≠i := by rintro rfl;exact h0 (hk _ hJ)
    unfold Parcel.rights Badge.wanted at hj
    split at hj
    · exact (mem_filter.mp ((mem_insert.mp hj).resolve_left ne)).1
    exact (ne (mem_singleton.mp hj)).elim
  exact (Badge.exposure_le a.history (show 0<periods from Sweep.positive) ht).trans
    ((mul_le_mul_of_nonneg_left (a.early_size hJ h0) (Nat.cast_nonneg _)).trans_eq (by ring))
end Scene
end Season
end Era
end
end R85
