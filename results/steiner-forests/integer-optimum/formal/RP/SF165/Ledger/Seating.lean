import RP.SF165.Ledger.Patches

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

variable [Fintype E] [QCode V] [QCode E] [QCode D] {Z : Finset (TrialID V E)}
  (M : Round a Z b key L s₀ τ z)
  (B₀ : Multi a key L s₀ z Q p f)
  (H₀ : ∀ J,Sole a (N.names J) L s₀ τ z J (g₀ J))

namespace Round
include M
set_option maxHeartbeats 800000
theorem positive_adjustment (J : Finset V) : 0 ≤ Cfg.a+adj a z J := by
  linarith only [(M.adjustment J).1,show 0≤Cfg.a by decide +kernel]

include B₀ H₀ in
theorem placed (hp : Rails.Last g P F T p) :
    Seats a p (adj a z) (netDue g P F (adj a z) (patch g P F f g₀)) := by
  have convert {r} (hr : r ∈ T) {U} (hu : U ∈ g.active r.old)
      {J} (ho : owners g P F (word g U)={J}) :
      netDue g P F (adj a z) (patch g P F f g₀) ⟨r,U⟩ =
        g₀ J ⟨r,U⟩-closePair g P F r (adj a z) J :=
    only_debit (o:=⟨r,U⟩) (f:=f) (g₀:=g₀) M.place (at_book.mpr ⟨hr,hu⟩) ho _
  have multi {r : Era V E} {U} (hm : mixed g P F (word g U)) :
      netDue g P F (adj a z) (patch g P F f g₀) ⟨r,U⟩ = netDue g P F (adj a z) f ⟨r,U⟩ :=
    congrArg (·-nearDue g P F (adj a z) ⟨r,U⟩) (split_mixed (o:=⟨r,U⟩) (f:=f) (g₀:=g₀) hm)
  refine ⟨hp,fun _ hh => (adjust_off hh).1,fun J =>
    (M.adjustment J).2.1.trans (M.adjustment J).2.2,?_,?_,?_,?_,?_⟩
  · intro r hr U hu hn
    by_cases hm : mixed g P F (word g U)
    · rw [multi (r:=r) hm]
      exact B₀.erratic _ hr U hu hm hn
    obtain ⟨J,ho⟩ := occupant hu hm
    rw [convert hr hu ho,ho,sum_singleton]
    exact solo_tax (H₀ J) hr hu ho
  · intro r hr U hu h₀ he
    by_cases hm : mixed g P F (word g U)
    · rw [multi (r:=r) hm]
      obtain ⟨h₁,h₂⟩ := B₀.ordinary _ hr U hu hm h₀ he
      exact ⟨(by decide +kernel : Cfg.a*2/3 ≤ Cfg.φ).trans h₁,fun _ => h₁,h₂⟩
    obtain ⟨J,ho⟩ := occupant hu hm
    rw [convert hr hu ho]
    have hJ : J ∈ owners g P F (word g U) := ho.symm ▸ mem_singleton_self _
    refine ⟨?_,fun h => (hm h).elim,fun h => (hm h.1).elim⟩
    by_cases hk : Rebate.Hold g P F h T J
    · have ht := occupied_two (Season.active_at hJ hu)
      have hx := he J hJ
      have h₂ : Era.count g P F r J = 2 :=
        le_antisymm (le_of_not_gt fun hv => hx ⟨hv,hk⟩) ht
      rw [closePair,ite_eq_left h₂]
      linarith only [(H₀ J).low _ hr U hu ho hk h₂,show Cfg.a*2/3 ≤ Cfg.a by decide +kernel]
    rw [closePair,(adjust_off hk).1,ite_self,sub_zero,mul_comm Cfg.a]
    exact (H₀ J).pure _ hr U hu ho hk (a.usual hr hu h₀ hJ).1
  · intro r hr U hu _ J ho h₂ hk
    rw [convert hr hu ho,closePair,ite_eq_left h₂]
    exact le_sub_iff_add_le.mpr ((H₀ J).low _ hr U hu ho hk h₂)
  · intro r hr U hu h₀ J hj hs
    by_cases hm : mixed g P F (word g U)
    · rw [multi (r:=r) hm,ite_eq_right (show owners g P F (word g U)≠{J} from
        fun h => Brief.no_mix h hm)]
      exact B₀.joined _ hr U hu hm h₀ J hj hs
    have he := position_exclusive hj hm
    rw [convert hr hu he,closePair,ite_eq_right hs.1.ne',sub_zero,ite_eq_left he]
    split
    next h => exact (H₀ J).follows _ hr U hu he hs h₀ h
    exact (H₀ J).positive _ hr U hu he
  · intro r hr J hs A hA hm hX
    refine ((H₀ J).face _ hr hs A hA hm hX).trans_eq (sum_congr rfl ?_)
    intro U hu
    rw [convert hr (hA hu) (hm _ hu).2,closePair,ite_eq_right hs.1.ne',sub_zero]

include B₀ H₀ in
theorem all_charges (hp : Rails.Last g P F T p) :
    (Public.Meter.read g P F T (Public.lastName g P h) b).award +
      (∑ J,adj a z J*(2*age g P F T J)) ≤
    total (Era.book g T) (patch g P F f g₀)+(Cfg.δ+10*Season.tiny)*g.bill F :=
  integrated M.place (cell_pay M.place M.share (M.placed B₀ H₀ hp) M.positive_adjustment)

end Round
end
end R65.Ledger
