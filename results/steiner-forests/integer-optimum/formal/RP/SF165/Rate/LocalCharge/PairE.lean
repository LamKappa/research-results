import RP.SF165.Rate.LocalCharge.PairB
import RP.SF165.Rate.LocalCharge.Minimum

/-! Complementary true rows cannot both be normal outside requesters.
For a capped companion, only its own single or its explicit cap term
pays the second half of the pair. -/
namespace R65.Rate.LocalCharge
noncomputable section
open R67 R67.Era R67.Era.Season Finset R67.Era.Season.Scene R65.Ledger
open R67.Era.Season.Scene.Brief (otherBasic realUse)
open R67.Guard (clip)
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {Y : ℚ} {T : Finset (Era V E)} {r : Era V E} {o o' o'' : Occ V E}
    {U U' U'' J : Finset V} {i j k : Mask D} {d : D}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}
    {z : Mask D → Rate.Action} {c : Ledger.Card D} {R : Finset D}
    {A : Finset (Finset V)}


namespace Panel
variable (C : Panel a R L s₀ z J c)
include C

theorem pairE (u : Attendee a J i o) (v : Entry a J j o')
    (ha : normalAsk a R L s₀ J c i)
    (hx : ¬exceptions g P F h T L J j) (hn : ¬c.inside (clip R j))
    (ht : a.edgeLabel j) (hk : kind g P h s₀ j=.capOrd)
    (he : i+j=finalMask g P F T J) :
    finalRate a z J ≤ amount a R L s₀ z J c o+amount a R L s₀ z J c o' := by
  obtain ⟨_,hi,ho,hu,_⟩ := show normalAsk a R L s₀ J c i from ha
  have hb : ¬routeB a R L s₀ J c i := by
    intro h
    have ht' := h.2.2.2.2
    rw [peer he] at ht'
    contradiction
  obtain ⟨h₁,h₂⟩ := C.walls hu ht ho he
  have hw := C.cap_wall v hx hn ht hk h₂
  rw [C.root,u.toEntry.payE ha hb,C.not_earned u hi ho h₁.1]
  by_cases hs : Era.weight g F o=1
  · rw [ite_eq_left hs]
    linarith only [C.wall_money u.toEntry hu ho h₁ hs,hw,
      e_single (s₀ i) (stage a z J)]
  rw [ite_eq_right hs]
  linarith only [hw,(C.funds.outer _ u.basic ho _ u.atTime).1,e_other (stage a z J)]

theorem normal_pair (u : Attendee a J i o) (v : Attendee a J j o')
    (ha : normalAsk a R L s₀ J c i) (he : i+j=finalMask g P F T J) :
    finalRate a z J ≤ amount a R L s₀ z J c o+amount a R L s₀ z J c o' := by
  by_cases hx : exceptions g P F h T L J j
  · rw [v.toEntry.exception hx]
    linarith only [C.guaranteed u.toEntry,C.bound.low,C.maximum]
  have hn := (C.stable he).not.mp ha.2.2.1
  by_cases ht : a.edgeLabel j
  · by_cases hk : kind g P h s₀ j=.capOrd
    · exact C.pairE u v.toEntry ha hx hn ht hk he
    exact (C.cannot_pair u v ha ⟨v.basic,hx,hn,ht,hk⟩ he).elim
  exact C.pairB u.toEntry v.toEntry ha ⟨v.basic,hx,hn,ht⟩ he

theorem pair (u : Attendee a J i o) (v : Attendee a J j o')
    (he : i+j=finalMask g P F T J) :
    finalRate a z J ≤ amount a R L s₀ z J c o+amount a R L s₀ z J c o' := by
  by_cases ha : normalAsk a R L s₀ J c i
  · exact C.normal_pair u v ha he
  by_cases hb : normalAsk a R L s₀ J c j
  · rw [add_comm]
    exact C.normal_pair v u hb ((add_comm ..).trans he)
  linarith only [C.root,C.full u.toEntry ha,C.full v.toEntry hb]

end Panel

end
end R65.Rate.LocalCharge
