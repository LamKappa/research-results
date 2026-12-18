import RP.SF85.TwoGeneral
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

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Rates (β)
namespace Board
variable (v : Board a cfg s₀ τ)
open Rates (Plan γ N N₅)


def rare (g : Net V E D) (r : Era V E) (i : Mask D) : ℚ :=
  if (showing g r i).card≤1 then events g r i else 0

omit [DecidableEq D] [Fintype E] in
theorem rare_le (a : Scene g P F h Y T) (hi : i ∈ g.labels P h) :
    (∑ r ∈ T,rare g r i*r.len) ≤ offset g P h i*g.publicTime P h i := by
  have h₀ := Net.endpoint_pos a.history hi
  have h₁ := Net.exposure_iff.mpr hi
  obtain ⟨d,hd⟩ := Net.activeD_nonempty a.history hi
  have hx := (mem_filter.mp hd).2
  rw [offset,Rates.decay]
  rcases le_total 1 (2/g.x P h i-1) with ht|ht
  · rw [min_eq_left ht,one_mul,use_time a.clock]
    exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
      (by unfold rare;split;exact le_rfl;exact Nat.cast_nonneg _) r.pos.le
  have he : (2/g.x P h i-1)*g.publicTime P h i=2*g.lastVisit P h i-g.publicTime P h i := by
    unfold Net.x
    field_simp
  rw [min_eq_right ht,he,le_sub_iff_add_le,use_time a.clock,←sum_add_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_left (time_prefix a.clock h₀.le) (by norm_num))
  rw [sum_filter,mul_sum]
  apply sum_le_sum
  intro r hr
  rw [←add_mul]
  split
  · apply mul_le_mul_of_nonneg_right _ r.pos.le
    unfold rare
    split
    next hm =>
      have hs : events g r i ≤ 1 := by unfold events;exact_mod_cast hm
      linarith only [hs]
    rw [zero_add]
    exact at_most _ _ hx
  next hn =>
    have hh : showing g r i=∅ := by
      apply eq_empty_of_forall_notMem
      intro U hu
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      exact hn (he ▸ late_bound a.clock a.history hr hu)
    simp [rare,events,hh]

def substitute (g : Net V E D) (P : Finset E) (h : History E)
    (r : Era V E) (i : Mask D) :=
  if 1<g.x P h i ∧ 1<(showing g r i).card then N₅ else N

def middle (i : Mask D) := v.slimCash i-3*γ*v.charged i+γ*v.debit i

omit tune in
theorem levels : N₅≤N ∧ Rates.ω*p≤N₅ ∧ k/3 ≤ N₅ ∧ 2*N₅≤k ∧ 0≤N₅ := by
  decide +kernel

theorem substitution_le (hi : i ∈ g.labels P h) :
    N₅ + (N-N₅)*offset g P h i ≤ v.middle i := by
  have hx := v.line_rate hi
  have hy := mul_nonneg (sub_nonneg.mpr (offset_ok a hi).2)
    (mul_nonneg Rates.γpos.le ((v.external_ok i).1))
  have hz := mul_nonneg (sub_nonneg.mpr (offset_ok a hi).2)
    (mul_nonneg Rates.γpos.le (v.debit_ok hi).1)
  unfold middle
  linarith only [hx,hy,hz]

theorem distribution (hi : i ∈ g.labels P h) :
    (∑ r ∈ T,substitute g P h r i*(events g r i*r.len)) ≤ v.middle i*g.publicTime P h i := by
  by_cases hx : 1<g.x P h i
  · have he (r : Era V E) :
        substitute g P h r i*(events g r i*r.len) =
        N₅*(events g r i*r.len)+(N-N₅)*(rare g r i*r.len) := by
      by_cases hm : 1 < (showing g r i).card
      · rw [substitute,ite_eq_left (And.intro hx hm),rare,ite_eq_right hm.not_ge]
        ring
      rw [substitute,ite_eq_right (fun he => hm he.2),rare,ite_eq_left (le_of_not_gt hm)]
      ring
    simp_rw [he]
    rw [sum_add_distrib,←mul_sum,←mul_sum,←use_time a.clock]
    linarith only [mul_le_mul_of_nonneg_left (rare_le a hi) (sub_nonneg.mpr levels.1),
      mul_le_mul_of_nonneg_right (v.substitution_le hi) (g.public_nn P h i)]
  have he : offset g P h i=1 := Rates.decay_low (Net.range_x a.history hi).1 (le_of_not_gt hx)
  have hh := v.substitution_le hi
  rw [he,mul_one,add_comm,sub_add_cancel] at hh
  simp only [substitute,hx,false_and,ite_false,←mul_sum,←use_time a.clock]
  exact mul_le_mul_of_nonneg_right hh (g.public_nn P h i)

end Board
end Scene
end Season
end Era
end
end R85
