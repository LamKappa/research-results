import RP.SF165.Ledger.Daily

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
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

variable [Fintype E] [QCode V] [QCode E] [QCode D] [Nonempty V] {Z : Finset (TrialID V E)}
  (M : Round a Z b key L s₀ τ z) (dd : Day a (N.names J) L s₀ τ z J f)

include M
theorem to_budget (N : Registers a) (J : Finset V) :
    (stage a z J).x * (∑ i ∈ a.pureWords J,flatPrice g P F h T i) +
    (∑ i ∈ g.labels P h,passive a z J i*g.publicTime P h i) +
    (stage a z J).y * limitPrice a J (N.names J) s₀ L τ z ≤
      budget a (N.names J) L s₀ τ z J := by
  refine le_trans (add_le_add (idle_cover M N J) le_rfl) ?_
  rw [←add_mul]
  exact le_sub_iff_add_le.mpr (Supply.Period.limit_eq M J (N.names J)).le

include dd in
theorem settle_day :
    Sole a (N.names J) L s₀ τ z J (custom a J f) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro r hr U hu _
    rw [custom]
    split
    next hi => exact dd.nn _ (at_book.mpr ⟨hr,hu⟩) hi
    exact le_rfl
  · intro r hr U hu ho hk h₂
    have hJ : J ∈ owners g P F (word g U) := ho.symm ▸ mem_singleton_self _
    have ht := terminal a.clock hr (mem_filter.mpr ⟨hu,hJ⟩) ho h₂
    have he : word g U ∈ a.pureWords J := ht.symm ▸ basic_last a (Rebate.last a.clock hk)
    rw [custom,ite_eq_left he]
    exact dd.endp hk _ (at_book.mpr ⟨hr,hu⟩) ht
  · intro r hr U hu ho hk hv
    have h₁ : word g U ∈ a.pureWords J :=
      mem_filter.mpr ⟨appears_public a.clock hr hu,⟨hv,card_eq_one.mpr ⟨_,ho⟩⟩,ho⟩
    rw [custom,ite_eq_left h₁]
    exact dd.free hk _ (at_book.mpr ⟨hr,hu⟩) h₁
  · intro r hr U hu ho hs hv ht
    have he := basic_private a hr hu hv ho
    rw [custom,ite_eq_left he]
    exact dd.marked r hr U hu he hs hv ht
  · intro r hr hs A ha hl hx
    refine (dd.covered r hr hs A ha hl hx).trans_eq (sum_congr rfl ?_)
    intro U hu
    exact (ite_eq_left (basic_private a hr (ha hu) (hl _ hu).1 (hl _ hu).2)).symm
  rw [masked_sum,sum_sub_distrib]
  have he := dd.net
  simp only [debit,gross,sum_sub_distrib,sum_add_distrib,advance_eq] at he
  rw [←mul_sum (a:=(stage a z J).x)] at he
  unfold advance
  linarith only [he,penalty_all a L J M.book.short,to_budget M N J]

end
end R65.Ledger
