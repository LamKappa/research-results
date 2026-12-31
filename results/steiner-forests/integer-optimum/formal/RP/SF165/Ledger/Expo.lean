import RP.SF165.Ledger.Benefits

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ w : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}

open R67.Era.Season.Scene.Brief (realUse one_floor singleTime nonSingle more two_parts young
  exclusive waiting withinOwners switchable stranded mixed position_exclusive width_positive)
open Supply.Pins (span span_time span_one fullDues wallet later live)
variable {key : Mask D → D} {z : Mask D → Rate.Action} {Q : Partition V}
    {N : Registers a} {f n : Occ V E → ℚ} {R : Finset D}

variable {g₀ : Finset V → Occ V E → ℚ}

open Supply.Period (limitPrice vacant vacant_cost vacant_timely vacant_fee)
open Supply.Pins (timelyOnly Held)

open R67.Era.Season.Scene.Brief (normalWeight ordinary_cap otherBasic normal_nn)

open R67.Guard (clip clip_eq)
open Supply.Pins.Measurement (uses core)
variable {B : Finset (Mask D)} {H : Mask D}

variable {c : Card D} {sp ask : Finset (Mask D)} {o' : Occ V E}

open R67.Era.Season.Scene.Brief (single_nn non_nn nonnegative_more no_one_time)
open Supply.Bias (faithful_basic)
variable {A : Finset (Finset V)}

open Supply.Bias (specials unitPay face benchmark skew skewSum)
variable (HJ : Rebate.Hold g P F h T J) (HP : Rebate.Fav g P F h T J)
   (W : Model a R L s₀ τ z J c)

variable [Fintype E] [QCode D] [QCode E] [QCode V] {Z : Finset (TrialID V E)}
  (M : Round a Z b key L s₀ τ z)


include HJ M
theorem crossed_words (R : Finset D) (c : Card D) (hi : i ∈ otherBasic a J)
    (ht : a.edgeLabel i) (hk : kind g P h s₀ i ≠ .capOrd) :
    ∃ p, Fits p a R L s₀ z J c i ∧
     p.due (Pricing.fraction g P h i) (freq g P F h T i)*g.publicTime P h i ≤ rhs a R L s₀ z J c i := by
  have hi' := (mem_filter.mp (mem_erase.mp hi).2).1
  have hs := (M.prices _ hi').1
  have h₁ := g.public_nn P h i
  let v := earns g P h s₀ z i
  let q := freq g P F h T i
  let y := Pricing.fraction g P h i
  by_cases hr : routeB a R L s₀ J c i
  · have hv : Fits (Channel.tierB (stage a z J) (s₀ i) v) a R L s₀ z J c i := by
      refine ⟨Channel.paid_B (M.permit HJ) hs,le_rfl,le_rfl,?_,?_⟩ <;>
        simp only [stipend,ht,not_true_eq_false,ite_false,hk,hr,ite_true,Channel.tierB,v]
    refine ⟨_,hv,?_⟩
    have hy := mul_le_mul_of_nonneg_right (Channel.remote (P:=stage a z J) (q:=q)
      (f:=y) (v:=v) (s:=s₀ i) hk) h₁
    rw [rhs,change,ite_eq_left hr,face_eq a hi']
    unfold q v y at hy
    linarith only [hy]
  have hu : ¬reverseB a R L s₀ J c i := fun h => (reverse_recipient h).2.2.2 ht
  have hv : Fits (Channel.tierE (stage a z J) (s₀ i) v) a R L s₀ z J c i := by
    refine ⟨Channel.paid_E (M.permit HJ) hs,le_rfl,le_rfl,?_,?_⟩ <;>
      simp only [stipend,ht,not_true_eq_false,ite_false,hk,hr,ite_true,Channel.tierE,v]
  refine ⟨_,hv,?_⟩
  rw [rhs,change,ite_eq_right hr,ite_eq_right hu,mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_right (Channel.local_quote hk) h₁

theorem invoices (R : Finset D) (c : Card D) (hi : i ∈ otherBasic a J) :
    ∃ p, Fits p a R L s₀ z J c i ∧
     p.due (Pricing.fraction g P h i) (freq g P F h T i)*g.publicTime P h i ≤ rhs a R L s₀ z J c i := by
  by_cases ht : a.edgeLabel i
  · by_cases hk : kind g P h s₀ i = .capOrd
    · exact spoken_cap HJ M R c hi ht hk
    exact crossed_words HJ M R c hi ht hk
  exact unspoken HJ M R c hi ht

include HP W in
theorem outside_net (hi : i ∈ otherBasic a J) (he : ¬exceptions g P F h T L J i)
    (hv : ¬c.inside (clip R i)) :
    over a R L s₀ z J c (amount a R L s₀ z J c) i ≤
      (stage a z J).lam * change a R L s₀ J c i := by
  have h₁ : i ∈ L.enabled := not_not.mp fun h => he (Or.inl h)
  obtain ⟨v,hv',hp⟩ := invoices HJ M R c hi
  have hh := (earned hv' W HJ HP hi he hv).trans hp
  unfold rhs at hh
  refine le_trans (net_floor HJ HP M hi h₁) ?_
  unfold priceAt
  dsimp only
  rw [ite_eq_right hv]
  linarith only [hh]

end
end R65.Ledger
