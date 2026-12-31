import RP.SF165.Supply.TwoExits

/-! A single Hall allocation covers all subfamilies of the quoted rows
at the last selection. Physical and height clipping use the new C21
parameters. Adapted from v3 Overdraft, SharedWindow and Credited. -/
namespace R65.Supply.Transport
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize prec prec_pos prec_eq ε p p_pos
open R67.Era (word sumOver sums nonnegative_sum)
open R67.Net (tag)
open scoped Classical
variable {V E D E₀ D₀ : Type} [DecidableEq V] [Fintype V]
    [DecidableEq E] [DecidableEq E₀] [DecidableEq D] [Fintype D₀]
    {o : Net V E₀ D₀} {T : Finset (Era V E₀)}
    {g : Net V E D} {F H : Finset E} {y : Mask D₀ → ℚ}
    {i j : Mask D₀} {I I' c : Finset (Mask D₀)}
    {U S : Finset V} {x v z : V} {e e₁ e₂ : E} {d : D} {r : Era V E₀}

namespace Frame
variable (a : Frame o T g F y)

open Convey
def stoppage (I : Finset (Mask D₀)) (H : Finset E) (x : V) :=
  (Cfg.ε/8)*a.purse I H x

def silenced (I : Finset (Mask D₀)) (H : Finset E) (r : Era V E₀) (U : Finset V) :=
  ∑ x ∈ U, if r.finish ≤ a.stoppage I H x then (1:ℚ) else 0

omit [DecidableEq D] in
theorem end_nn (I : Finset (Mask D₀)) (H : Finset E) (x : V) :
    0 ≤ a.stoppage I H x := mul_nonneg (by norm_num [Cfg.ε]) (a.money_nn ..)

omit [DecidableEq D] in
theorem silenced_nn (I : Finset (Mask D₀)) (H : Finset E) (r : Era V E₀)
    (U : Finset V) : 0 ≤ a.silenced I H r U :=
  sum_nonneg fun _ _ => by split <;> norm_num


theorem by_finish (hr : r ∈ T) (hu : U ∈ o.active r.old) (ht : a.Pertains c U) :
    r.finish ≤ (Cfg.ε/8)*(radius*y (word o U)) := by
  rw [←mul_assoc,units_time]
  exact a.duration r hr U hu ht.row

theorem selected_cover (hr : r ∈ T) (hu : U ∈ o.active r.old)
    (hf : a.frames I H) (ht : a.Pertains c U) (hi : word o U ∈ I)
    (hm : ¬a.labelEdges c U ⊆ a.inner I) :
    1 ≤ a.silenced I H r U := by
  obtain ⟨e,he,hne⟩ := not_subset.mp hm
  obtain ⟨v,hv,h₁⟩ := a.local_one hf ht hi he hne
  have h₂ : r.finish ≤ a.stoppage I H v := (a.by_finish hr hu ht).trans
    (mul_le_mul_of_nonneg_left h₁ (by norm_num [Cfg.ε]))
  rw [silenced,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast card_pos.mpr (show (U.filter (fun x => r.finish ≤ a.stoppage I H x)).Nonempty
    from ⟨v,mem_filter.mpr ⟨hv,h₂⟩⟩)

theorem stop_local (hr : r ∈ T) (hu : U ∈ o.active r.old)
    (hf : a.frames I H) (c : Finset (Mask D₀)) :
    (if word o U ∈ I then a.claimCost c r U else 0) ≤
      (∑ e ∈ a.inner I, a.piece c r U e)+2*a.silenced I H r U := by
  have hn := sum_nonneg (s:=a.inner I) fun e _ => (a.basic_width r c U e).1
  have hq := mul_nonneg (by norm_num : (0:ℚ) ≤ 2) (a.silenced_nn I H r U)
  split
  next hi =>
    rcases a.or_zero c r U with ht|hz
    · by_cases hm : a.labelEdges c U ⊆ a.inner I
      · refine le_add_of_le_of_nonneg ?_ hq
        rw [←a.split_bill r c U]
        apply le_of_eq
        exact (sum_subset (show a.inner I ⊆ F from filter_subset ..)
          (fun e _ he => ite_eq_right (fun h => he (hm h)))).symm
      · have hx : a.claimCost c r U ≤ 2 := by
          have hh : (g.width F (tag U):ℚ) ≤ 2 := by exact_mod_cast ht.narrow
          exact (a.claim_bound c r U).2.trans (ht.rate.trans (by
            unfold Cfg.phys; linarith only [hh]))
        exact hx.trans (by linarith only [hn,a.selected_cover hr hu hf ht hi hm])
    rw [hz]; exact add_nonneg hn hq
  next => exact add_nonneg hn hq

omit [DecidableEq D] in
theorem time_value (r : Era V E₀) (I : Finset (Mask D₀)) (H : Finset E) :
    (∑ U ∈ o.active r.old, a.silenced I H r U*r.len) ≤
      ∑ x, if r.finish ≤ a.stoppage I H x then r.len else 0 := by
  let f x : ℚ := if r.finish ≤ a.stoppage I H x then 1 else 0
  have h₁ (U : Finset V) :
      a.silenced I H r U*r.len=∑ x, if x ∈ U then f x*r.len else 0 := by
    rw [←sum_filter,silenced,sum_mul]
    simp [f]
  rw [sum_congr rfl fun U _ => h₁ U,sum_comm]
  apply sum_le_sum
  intro x _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  have hh : (↑((o.active r.old).filter fun U => x ∈ U).card:ℚ) ≤ 1 := by
    exact_mod_cast R67.Era.Docket.hour (g:=o) r x
  unfold f
  split
  · rw [one_mul]; exact mul_le_of_le_one_left r.pos.le hh
  · simp
omit [DecidableEq D] in
theorem overdraft (hf : a.frames I H) :
    2*sumOver o T (a.silenced I H) ≤ Cfg.ε * ∑ e ∈ F,a.clipped I e := by
  have h := sum_le_sum (s:=T) (fun r _ => a.time_value r I H)
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ)≤2)).trans
  rw [sum_comm]
  have he := sum_le_sum (s:=univ) fun x _ => a.horizon _ (a.end_nn I H x)
  simp only [sum_filter] at he
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℚ)≤2)).trans
  unfold stoppage
  rw [←mul_sum]
  have hz := sum_nonneg (s:=F) fun e _ => a.clipped_nn I e
  linarith only [mul_le_mul_of_nonneg_left (a.bank hf) Cfg.ε_pos.le,
    mul_nonneg Cfg.ε_pos.le hz]

theorem weighted_cuts (c : Finset (Mask D₀)) (I : Finset (Mask D₀)) :
    (∑ i ∈ I,a.source c i) ≤ ∑ e ∈ F,top (a.quota c) I e := by
  obtain ⟨H,hf⟩ := a.frames_some I
  rw [a.sources]
  refine le_trans ?_ (a.all_peaks c I)
  apply le_trans _ (add_le_add_right (a.overdraft hf) _)
  unfold worth receipt sumOver
  rw [sum_comm (s:=a.inner I) (t:=T),mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro r hr
  rw [sum_comm (s:=a.inner I),mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro U hU
  rw [←sum_mul,←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right (a.stop_local hr hU hf c) r.pos.le

def transfers (c : Finset (Mask D₀)) (z : Mask D₀ → E → ℚ) :=
  Convey.Distribution (a.entries) (F) (a.source c) (a.quota c) z

/-- Single-cut tags and both legs of a pass use a single finite Hall instance.
Each edge is indexed by its original identity. Arbitrarily many scales may coexist. -/
theorem possible (c : Finset (Mask D₀)) :
    ∃ z,a.transfers c z :=
  distribute ⟨fun _ hi => (a.source_bounds c hi).1,
    fun _ _ _ _ => (a.quota_bounds ..).1,fun S _ => a.weighted_cuts c S⟩

variable {δ₀ : Mask D₀ → E → ℚ}
theorem actual_edge (ht : a.transfers c δ₀) (hi : i ∈ a.entries)
    (he : e₁ ∈ F) (h₁ : 0 < δ₀ i e₁) : a.touched i e₁ := by
  by_contra hn
  have hh : a.quota c i e₁ ≤ 0 := by
    apply le_trans (a.quota_bounds ..).2.2
    rw [chip,ite_eq_right hn,mul_zero]
  have hv : top (a.quota c) {i} e₁ ≤ 0 := Convey.maximum le_rfl
    (fun j hj => by rw [mem_singleton.mp hj];exact hh)
  have h₀ := (ht.supply _ (singleton_subset_iff.mpr hi) _ he).trans hv
  rw [sum_singleton] at h₀
  exact (lt_irrefl _ (h₁.trans_le h₀))

theorem bounded_all (ht : a.transfers c δ₀) (hI : I ⊆ a.entries)
    (he : e₁ ∈ F) :
    ∑ i ∈ I,δ₀ i e₁ ≤ a.receipt c e₁+Cfg.ε*g.cost e₁ :=
  (ht.supply _ hI _ he).trans (Convey.maximum
    (add_nonneg (a.affordable ..).1 (mul_nonneg Cfg.ε_pos.le (g.nn _)))
    (fun i _ => (a.quota_bounds c i e₁).2.1))

theorem bounded_small (ht : a.transfers c δ₀) (hI : I ⊆ a.entries)
    (he : e₁ ∈ F) {b : ℚ} (hb : 0 ≤ b)
    (hcap : ∀ i ∈ I,y i ≤ b) :
    ∑ i ∈ I,δ₀ i e₁ ≤ (Cfg.phys+Cfg.ε)*(window*b) := by
  have hp := add_nonneg phys_pos.le Cfg.ε_pos.le
  refine (ht.supply _ hI _ he).trans
    (Convey.maximum (mul_nonneg hp (mul_nonneg wide.le hb)) ?_)
  intro i hi
  exact (a.quota_bounds c i e₁).2.2.trans (mul_le_mul_of_nonneg_left
    ((a.chip_bounds i e₁).2.2.trans (mul_le_mul_of_nonneg_left (hcap _ hi) wide.le)) hp)

end Frame
end
end R65.Supply.Transport