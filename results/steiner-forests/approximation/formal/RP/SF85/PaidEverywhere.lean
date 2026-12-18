import RP.SF85.LargeActual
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
open Rates (b₀ χ)
variable (w : Family a) (hr : r ∈ T) (hu : U ∈ g.active r.old)

include hr hu


theorem every_slot :
    v.whole r U ≤ v.cashAt w r U + discarded g P h (word g U)+10*v.missed (word g U) := by
  have hn : 0<(owners g P F (word g U)).card := card_pos.mpr (owner_nonempty hu)
  have hw := a.width_floor hr hu
  have h₁ := discarded_nn g P h (word g U)
  have h₂ := mul_nonneg (show (0:ℚ)≤10 by norm_num) (v.missed_nn (word g U))
  by_cases hp : (owners g P F (word g U)).card=1
  · exact (v.pure_lump w hr hu hp).trans (add_le_add (le_add_of_nonneg_right h₁) le_rfl)
  refine le_trans ?_ (le_add_of_nonneg_right h₂)
  by_cases hd : (owners g P F (word g U)).card=2
  · by_cases h : g.width F (Net.tag U)=2
    · exact v.paid_pair w hr hu hd h
    exact (v.many_pair w hr hu hd (by omega)).trans (le_add_of_nonneg_right h₁)
  refine le_trans ?_ (le_add_of_nonneg_right h₁)
  by_cases hc : g.width F (Net.tag U)=3
  · exact v.triple_paid w hr hu (by omega) hc
  exact v.large_paid w hr hu (by omega) (by omega)

omit hr hu in
omit [DecidableEq D] in
theorem discarded_sum (a : Scene g P F h Y T) :
    sumOver g T (fun _ U => discarded g P h (word g U)) ≤ ε*g.bill F := by
  rw [label_bill a.clock (discarded g P h)]
  have hs : Badge.omitted g P h periods ⊆ g.labels P h := filter_subset ..
  simp only [discarded,ite_mul,one_mul,zero_mul,←sum_filter,filter_mem_eq_inter,
    inter_eq_right.mpr hs]
  have hx := Badge.excess a.history (d:=periods) Sweep.positive
  rw [div_eq_mul_inv,show (periods:ℚ)⁻¹=ε by norm_num [periods,ε],mul_comm] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left a.vol_le eps_pos.le)

omit hr hu in
theorem missed_sum :
    sumOver g T (fun _ U => v.missed (word g U))=a.lost v.menu := by
  rw [label_bill a.clock v.missed]
  simp only [missed,lost,ite_mul,one_mul,zero_mul]

omit hr hu in
theorem every_time :
    sumOver g T v.whole ≤ sumOver g T (v.revenue v.rule (v.slots w v.rule)) +
      (ε*g.bill F + 10*a.lost v.menu) := by
  have he := sums (g:=g) (T:=T) (fun _ hr _ hu => v.every_slot w hr hu)
  rw [total_add,total_add,total_mul,v.missed_sum,add_assoc] at he
  exact he.trans (add_le_add le_rfl (add_le_add (discarded_sum a) le_rfl))

omit hr hu in
theorem settled (hi : room cfg) (hl : tiny≤ε) (hc : v.capacity) : Posts v := by
  let : Nonempty V := ⟨(g.ask (v.menu.packet 0 center)).1⟩
  obtain ⟨W⟩ := family a
  apply v.receipts_due W hc hl hi
  linarith only [v.every_time W,mul_nonneg eps_pos.le (g.bill_nn F)]

end Board
end Scene
end Season
end Era
end
end R85
