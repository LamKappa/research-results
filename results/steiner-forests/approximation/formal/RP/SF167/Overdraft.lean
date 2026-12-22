import RP.SF167.PocketProof
namespace R67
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

namespace Docket
variable (a : Docket g P F h Y T)
open Parcel
variable [DecidableEq D] {c : Finset (Mask D)} {H : Finset E}

def stoppage (J : Finset V) (I : Finset (Mask D)) (H : Finset E) (x : V) :=
  (ε/8)*a.purse J I H x

def silenced (J : Finset V) (I : Finset (Mask D)) (H : Finset E) (r : Era V E) (U : Finset V) :=
  ∑ x ∈ U, if r.finish ≤ a.stoppage J I H x then (1:ℚ) else 0

omit [DecidableEq D] in
theorem end_nn (J : Finset V) (I : Finset (Mask D)) (H : Finset E) (x : V) :
    0 ≤ a.stoppage J I H x := mul_nonneg (by norm_num [ε]) (a.money_nn ..)

omit [DecidableEq D] in
theorem silenced_nn (J : Finset V) (I : Finset (Mask D)) (H : Finset E) (r : Era V E)
    (U : Finset V) : 0 ≤ a.silenced J I H r U :=
  sum_nonneg fun _ _ => by split <;> norm_num

theorem by_finish (hr : r ∈ T) (hu : U ∈ g.active r.old) (ht : a.pertains c J r U) :
    r.finish ≤ (ε/8)*(radius*g.publicTime P h (word g U)) := by
  have h2 := late_bound a.clock a.history hr hu
  rw [←mul_assoc,units_time]
  exact h2.trans (a.limitTime J _ ht.1)

theorem selected_cover (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hf : a.frames J I H) (ht : a.pertains c J r U) (hi : word g U ∈ I)
    (hm : ¬a.labelEdges J U ⊆ a.inner J I) :
    1 ≤ a.silenced J I H r U := by
  obtain ⟨e,he,hne⟩ := not_subset.mp hm
  obtain ⟨v,hv,h₁⟩ := a.local_one hr hu hf ht hi he hne
  have h₂ : r.finish ≤ a.stoppage J I H v := (a.by_finish hr hu ht).trans
    (mul_le_mul_of_nonneg_left h₁ (by norm_num [ε]))
  rw [silenced,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card_pos.mpr (show (U.filter (fun x => r.finish ≤ a.stoppage J I H x)).Nonempty
    from ⟨v,mem_filter.mpr ⟨hv,h₂⟩⟩)

theorem stop_local (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hf : a.frames J I H) (c : Finset (Mask D)) :
    (if word g U ∈ I then a.claimCost c J r U else 0) ≤
      (∑ e ∈ a.inner J I, a.piece c J r U e)+2*a.silenced J I H r U := by
  have hn := sum_nonneg (s:=a.inner J I) fun e _ => (a.basic_width hr hu c J e).1
  have hq := mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (a.silenced_nn J I H r U)
  split
  next hi =>
    rcases a.pertains_or c J r U with ht|hz
    · by_cases hm : a.labelEdges J U ⊆ a.inner J I
      · refine le_add_of_le_of_nonneg ?_ hq
        rw [←a.split_bill hr hu c J]
        apply le_of_eq
        exact (sum_subset (show a.inner J I ⊆ tree g P F J from filter_subset ..)
          (fun e _ he => ite_eq_right (fun h => he (hm h)))).symm
      · have hx : a.claimCost c J r U ≤ 2 := by
          apply (a.claim_bound hr hu c J).2.trans
          apply (a.slope_good J U).2.trans
          split <;> norm_num [p]
        exact hx.trans (by linarith only [hn,a.selected_cover hr hu hf ht hi hm])
    rw [hz]; exact add_nonneg hn hq
  next => exact add_nonneg hn hq

omit [Fintype D] in
omit [DecidableEq D] in
theorem hour (r : Era V E) (x : V) :
    ((g.active r.old).filter fun U => x ∈ U).card ≤ 1 := by
  apply card_le_one.mpr
  intro U hu S hs
  obtain ⟨ha,hx⟩ := mem_filter.mp hu
  obtain ⟨hb,hy⟩ := mem_filter.mp hs
  exact ((g.eq_of_in_part (parent_part ha) _).mp hx).trans
    ((g.eq_of_in_part (parent_part hb) _).mp hy).symm

omit [DecidableEq D] in
theorem time_value (r : Era V E) (J : Finset V) (I : Finset (Mask D)) (H : Finset E) :
    (∑ U ∈ g.active r.old, a.silenced J I H r U*r.len) ≤
      ∑ x, if r.finish ≤ a.stoppage J I H x then r.len else 0 := by
  let f x : ℚ := if r.finish ≤ a.stoppage J I H x then 1 else 0
  have h₁ (U : Finset V) :
      a.silenced J I H r U*r.len=∑ x, if x ∈ U then f x*r.len else 0 := by
    rw [←sum_filter,silenced,sum_mul]
    simp [f]
  rw [sum_congr rfl fun U _ => h₁ U,sum_comm]
  apply sum_le_sum
  intro x _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have hh : (↑((g.active r.old).filter fun U => x ∈ U).card:ℚ) ≤ 1 := by
    exact_mod_cast hour (g:=g) r x
  unfold f
  split
  · rw [one_mul]; exact mul_le_of_le_one_left r.pos.le hh
  · simp
end Docket
end Era
end
end R67
