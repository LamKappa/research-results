import RP.SF165.Supply.Bias.Terms
import RP.SF165.Rate.Graph.EvenHull

/-! A zero on a forced basic signature is corrected at one original
pivot coordinate. The payback is charged across all other *whole*
signatures, including mixed signatures with the same local restriction. -/
namespace R65.Supply.Bias
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open scoped Classical

open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub finalMask)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene.Brief (otherBasic nonSingle singleTime more two_parts mixed)
open R67.Guard (clip clip_eq)
open Ledger (Round Registers stage special)
open Rebate (Hold Fav)

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    {g : Net V E D} {P F : Finset E} {R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o : Occ V E} {d : D}
    {i j H : Mask D} {I B S : Finset (Mask D)}
    {s₀ : Mask D → ℚ} {τ : ℚ} {L : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {a : Scene g P F h Y T}
    {z : Mask D → Rate.Action} {Z : Finset (TrialID V E)}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}


open R67.Era.Season.Scene.Brief (signal_pr difference)
open Pins.Measurement (uses)
open Rate.Graph (oneBit_bounds)
variable {f : Mask D →ₗ[Bit] Bit} {d₀ : D}

def repairs (a : Scene g P F h Y T) (J : Finset V) :=
  (otherBasic a J).filter fun i => 0 < difference g P F h T i
def port (a : Scene g P F h Y T) (J : Finset V) (d₀ : D) (i : Mask D) :=
  if ht : ∃ d ∈ a.pivot J,i d ≠ 0 then ht.choose else d₀
def changed (a : Scene g P F h Y T) (J : Finset V) (d₀ : D) (f : Mask D →ₗ[Bit] Bit) :
    Mask D →ₗ[Bit] Bit :=
  f + ∑ i ∈ repairs a J,(1-f i) • LinearMap.proj (R:=Bit) (φ:=fun _ : D => Bit) (port a J d₀ i)
def wanted (a : Scene g P F h Y T) (J : Finset V) (f : Mask D →ₗ[Bit] Bit) (i : Mask D) :=
  if i ∈ repairs a J then 1 else f i

def loss (a : Scene g P F h Y T) (J : Finset V) (d₀ : D) (f : Mask D →ₗ[Bit] Bit) (i j : Mask D) :=
  if i≠j ∧ j (port a J d₀ i)≠0 then 1-oneBit (f i) else 0

def totalLoss (a : Scene g P F h Y T) (J : Finset V) (d₀ : D) (f : Mask D →ₗ[Bit] Bit)
    (j : Mask D) := ∑ i ∈ repairs a J,loss a J d₀ f i j

def expense (a : Scene g P F h Y T) (J : Finset V)
    (f : Mask D →ₗ[Bit] Bit) (i : Mask D) :=
  if i ∈ repairs a J then
     (Pricing.fraction g P h i*g.publicTime P h i)*(1-oneBit (f i)) else 0

section
omit [DecidableEq D]

theorem original (hi : i ∈ repairs a J) : i ∈ otherBasic a J := (mem_filter.mp hi).1
theorem required (hi : i ∈ repairs a J) : Pricing.priority g P h i=true :=
  signal_pr (a:=a) (mem_filter.mp hi).2

theorem selected (hi : i ∈ repairs a J) (d₀ : D) :
    port a J d₀ i ∈ a.pivot J ∧ i (port a J d₀ i) ≠ 0 := by
  obtain ⟨_,hm,he⟩ := mem_filter.mp (other.mp (original hi)).2
  have ht := a.pivots hm.1 (show J ∈ owners g P F i from he.symm ▸ mem_singleton_self _)
  rw [port,dite_eq_left ht]
  exact ht.choose_spec

theorem distinct_ports (hj : j ∈ g.labels P h) (hp : Pricing.priority g P h j=true)
    (hi : i ∈ repairs a J) (hn : i≠j) (d₀ : D) : j (port a J d₀ i)=0 := by
  by_contra h
  have h₁ := other_label (original hi)
  exact hn (R67.Net.exclusive a.history h₁ hj ((Pricing.preferred a.history h₁).mp (required hi))
    ((Pricing.preferred a.history hj).mp hp) (selected hi d₀).2 h)

theorem expand (a : Scene g P F h Y T) (J : Finset V) (d₀ : D) (f : Mask D →ₗ[Bit] Bit)
    (j : Mask D) :
    changed a J d₀ f j=f j+∑ i ∈ repairs a J,(1-f i)*j (port a J d₀ i) := by
  simp only [changed,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    LinearMap.proj_apply,smul_eq_mul]

theorem unchanged (hh : Hold g P F h T J) (hp : Fav g P F h T J)
    (hf : f (finalMask g P F T J)=1) (d₀ : D) :
    changed a J d₀ f (finalMask g P F T J)=1 := by
  rw [expand,hf,sum_eq_zero,add_zero]
  intro i hi
  rw [distinct_ports (basic_label (basic_head a hh)) hp hi (other.mp (original hi)).1,mul_zero]

theorem corrected (hi : i ∈ repairs a J) (d₀ : D) (f : Mask D →ₗ[Bit] Bit) :
    changed a J d₀ f i=1 := by
  rw [expand,sum_eq_single_of_mem i hi]
  · rw [(bit_cases _).resolve_left (selected hi d₀).2,mul_one];abel
  intro j hj hn
  rw [distinct_ports (other_label (original hi)) (required hi) hj hn,mul_zero]

theorem loss_nn (a : Scene g P F h Y T) (J : Finset V)
    (d₀ : D) (f : Mask D →ₗ[Bit] Bit) (i j : Mask D) :
    0 ≤ loss a J d₀ f i j := by
  unfold loss
  split
  · exact sub_nonneg.mpr (oneBit_bounds _).2
  exact le_rfl

theorem loss_total_nn (a : Scene g P F h Y T) (J : Finset V)
    (d₀ : D) (f : Mask D →ₗ[Bit] Bit) (j : Mask D) :
    0 ≤ totalLoss a J d₀ f j := sum_nonneg fun _ _ => loss_nn ..

theorem paid_change (a : Scene g P F h Y T) (J : Finset V)
    (d₀ : D) (f : Mask D →ₗ[Bit] Bit) (j : Mask D) :
    changed a J d₀ f j=wanted a J f j ∨ 1 ≤ totalLoss a J d₀ f j := by
  by_cases hj : j ∈ repairs a J
  · exact .inl ((corrected hj d₀ f).trans (ite_eq_left hj).symm)
  by_cases ht : 1 ≤ totalLoss a J d₀ f j
  · exact .inr ht
  left
  rw [wanted,ite_eq_right hj,expand,sum_eq_zero,add_zero]
  intro i hi
  by_cases hd : j (port a J d₀ i)=0
  · rw [hd,mul_zero]
  have hx : f i≠0 := by
    intro he
    apply ht
    apply le_trans _ (single_le_sum (f:=fun i => loss a J d₀ f i j)
      (fun _ _ => loss_nn ..) hi)
    have hn : i≠j := fun h => hj (h ▸ hi)
    simp [loss,hn,hd,he,oneBit]
  rw [(bit_cases _).resolve_left hx,sub_self,zero_mul]

theorem one_cost (hi : i ∈ repairs a J) (d₀ : D) (f : Mask D →ₗ[Bit] Bit) :
    (∑ j ∈ g.labels P h,loss a J d₀ f i j*g.publicTime P h j) ≤ expense a J f i := by
  have hm := Pricing.other_mentions a.history (other_label (original hi))
    (required hi) (selected hi d₀).2
  have he := mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (oneBit_bounds (f i)).2)
  rw [expense,ite_eq_left hi,mul_comm _ (1-oneBit _)]
  simpa only [loss,ite_mul,zero_mul,←sum_filter,←mul_sum] using! he

theorem all_cost (a : Scene g P F h Y T) (J : Finset V) (d₀ : D)
    (f : Mask D →ₗ[Bit] Bit) :
    (∑ j ∈ g.labels P h,totalLoss a J d₀ f j*g.publicTime P h j) ≤
      ∑ i ∈ otherBasic a J,expense a J f i := by
  simp only [totalLoss,sum_mul]
  rw [sum_comm]
  apply le_trans (sum_le_sum (s:=repairs a J) (fun _ hi => one_cost hi d₀ f))
  exact le_of_eq (sum_subset (filter_subset ..) (fun i _ hn => ite_eq_right hn))

end

omit [DecidableEq D] in
theorem supported (N : Registers a) (hf : uses (N.names J) f) (d₀ : D) :
    uses (N.names J) (changed a J d₀ f) := by
  intro j hj
  rw [expand,hf j hj,sum_eq_zero,zero_add]
  exact fun _ hi => by rw [hj _ (N.sub _ (selected hi d₀).1),mul_zero]

end
end R65.Supply.Bias
