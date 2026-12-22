import RP.SF167.Overdraft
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

open Convey

omit [DecidableEq D] in
theorem overdraft (hf : a.frames J I H) :
    2*sumOver g T (a.silenced J I H) ≤ ε * ∑ e ∈ tree g P F J,a.clipped J I e := by
  have h := sum_le_sum (s:=T) (fun r _ => a.time_value r J I H)
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℚ)≤2)).trans
  rw [sum_comm]
  have he := sum_le_sum (s:=univ) fun x _ => time_prefix a.clock (a.end_nn J I H x)
  simp only [sum_filter] at he
  apply (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℚ)≤2)).trans
  unfold stoppage
  rw [←mul_sum]
  have hz := sum_nonneg (s:=tree g P F J) fun e _ => a.clipped_nn J I e
  linarith only [mul_le_mul_of_nonneg_left (a.bank hf) eps_pos.le,
    mul_nonneg eps_pos.le hz]

theorem weighted_cuts (c : Finset (Mask D)) (J : Finset V) (I : Finset (Mask D)) :
    (∑ i ∈ I,a.source c J i) ≤ ∑ e ∈ tree g P F J,top (a.quota c J) I e := by
  obtain ⟨H,hf⟩ := a.frames_some J I
  rw [a.sources]
  refine le_trans ?_ (a.all_peaks c J I)
  apply le_trans _ (add_le_add_right (a.overdraft hf) _)
  unfold worth receipt sumOver
  rw [sum_comm (s:=a.inner J I) (t:=T),mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro r hr
  rw [sum_comm (s:=a.inner J I),mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro U hU
  rw [←sum_mul,←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right (a.stop_local hr hU hf c) r.pos.le

def transfers (c : Finset (Mask D)) (J : Finset V) (z : Mask D → E → ℚ) :=
  Convey.Distribution (a.entries J) (tree g P F J) (a.source c J) (a.quota c J) z

/-- Single-cut tags and both legs of a pass use a single finite Hall instance.
Each edge is indexed by its original identity. Arbitrarily many scales may coexist. -/
theorem possible (c : Finset (Mask D)) (J : Finset V) :
    ∃ z,a.transfers c J z :=
  distribute ⟨fun _ hi => (a.source_bounds c J (a.publicRow J hi)).1,
    fun _ _ _ _ => (a.quota_bounds ..).1,fun S _ => a.weighted_cuts c J S⟩

variable {δ₀ : Mask D → E → ℚ}
theorem actual_edge (ht : a.transfers c J δ₀) (hi : i ∈ a.entries J)
    (he : e₁ ∈ tree g P F J) (h₁ : 0 < δ₀ i e₁) : a.touched J i e₁ := by
  by_contra hn
  have hh : a.quota c J i e₁ ≤ 0 := by
    apply le_trans (a.quota_bounds ..).2.2
    rw [chip,ite_eq_right hn,mul_zero]
  have hv : top (a.quota c J) {i} e₁ ≤ 0 := Convey.maximum le_rfl
    (fun j hj => by rw [mem_singleton.mp hj];exact hh)
  have h₀ := (ht.supply _ (singleton_subset_iff.mpr hi) _ he).trans hv
  rw [sum_singleton] at h₀
  exact (lt_irrefl _ (h₁.trans_le h₀))

theorem bounded_all (ht : a.transfers c J δ₀) (hI : I ⊆ a.entries J)
    (he : e₁ ∈ tree g P F J) :
    ∑ i ∈ I,δ₀ i e₁ ≤ a.receipt c J e₁+ε*g.cost e₁ :=
  (ht.supply _ hI _ he).trans (Convey.maximum
    (add_nonneg (a.affordable ..).1 (mul_nonneg eps_pos.le (g.nn _)))
    (fun i _ => (a.quota_bounds c J i e₁).2.1))

theorem bounded_small (ht : a.transfers c J δ₀) (hI : I ⊆ a.entries J)
    (he : e₁ ∈ tree g P F J) {b : ℚ} (hb : 0 ≤ b)
    (hcap : ∀ i ∈ I,g.publicTime P h i ≤ b) :
    ∑ i ∈ I,δ₀ i e₁ ≤ (p+ε)*(window*b) := by
  have hp := add_nonneg p_pos.le eps_pos.le
  refine (ht.supply _ hI _ he).trans
    (Convey.maximum (mul_nonneg hp (mul_nonneg wide.le hb)) ?_)
  intro i hi
  exact (a.quota_bounds c J i e₁).2.2.trans (mul_le_mul_of_nonneg_left
    ((a.chip_bounds J i e₁).2.2.trans (mul_le_mul_of_nonneg_left (hcap _ hi) wide.le)) hp)
end Docket
end Era
end
end R67
