import RP.SF165.Rate.PairCore
import RP.SF165.Rate.ActionCosts

namespace R65.Rate
open Cfg
namespace Paid
variable {k : Kind} {s f : ℚ} {miss : Bool} {z : Action}
variable (hz : Paid k s f miss z)
include hz

theorem has_mixed {c : Bill} (hc : c ∈ billsMixed) :
    -σ ≤ margin k z.toSignal (contract k s f) z.toBody c :=
  hz.money _ (List.mem_append.mpr (.inr hc))

theorem pair_price (wide : Bool) :
    pairMax s f k.pr wide z.sendB ≤ paired s f wide z.toBody-z.K+σ := by
  cases wide
  · exact due_of (hz.has_mixed (c:=.pair) (by decide +kernel))
  exact due_of (hz.has_mixed (c:=.wide) (by decide +kernel))

theorem known_pair (wide : Bool) {p : Pair} (hp : p.Valid) {J K : Role} {A B : Plan}
    (ha : Permits J A) (hb : Permits K B) :
    let y := paired s f wide z.toBody-z.K+σ+p.free*d
    p.reg k.pr wide z.sendB s (peakR s k.pr wide p.half A) (peakS s wide B) ≤ y ∧
    p.irreg k.pr wide z.sendB s f ≤ y := by
  have h₁ := ha.peakR_le s k.pr wide p.half
  have h₂ := hb.peakS_le s wide
  have h₃ := (Pair.mono (p:=p) (s:=s) (f:=f) (pr:=k.pr) (wide:=wide)
    (send:=z.sendB) h₁ h₂).trans (pairCost_max ((pair_mem p).mpr hp) s f k.pr wide z.sendB)
  exact max_le_iff.mp (sub_le_iff_le_add.mp (h₃.trans (hz.pair_price wide)))

theorem unknown_pair :
    z.N ≤ paired s f false z.toBody + 1-z.hazard+(if z.send then ex else -doc)+σ := by
  have h := hz.has_mixed (c:=.unkPair) (by decide +kernel)
  change -σ ≤ paired s f false z.toBody - z.N + 1-z.hazard+(if z.send then ex else -doc) at h
  linarith only [h]

theorem unknown_wide :
    let v := paired s f true z.toBody
    z.N ≤ v + 1-Q + σ ∧
    z.N+doc+K*f ≤ v + 1-Q + relief k s f + σ ∧
    z.N+(if z.send then 0 else doc+K*f) ≤ v + relief k s f + σ := by
  have h₀ := hz.has_mixed (c:=.ut0) (by decide +kernel)
  have h₁ := hz.has_mixed (c:=.ut1) (by decide +kernel)
  have h₂ := hz.has_mixed (c:=.ut2) (by decide +kernel)
  change -σ ≤ paired s f true z.toBody-z.N+1-Q at h₀
  change -σ ≤ paired s f true z.toBody-z.N+1-Q-doc-K*f+relief k s f at h₁
  change -σ ≤ paired s f true z.toBody-z.N+relief k s f-(if z.send then 0 else doc+K*f) at h₂
  exact ⟨by linarith only [h₀],by linarith only [h₁],by linarith only [h₂]⟩

theorem triple :
    let v := w+C+r*z.v/3-s*z.v
    tripleCost s ≤ v-z.K+σ ∧ z.N+2*K/3+doc ≤ v+1-Q+σ := by
  have h₁ := hz.has_mixed (c:=.three) (by decide +kernel)
  have h₂ := hz.has_mixed (c:=.unkThree) (by decide +kernel)
  change -σ ≤ w+C+r*z.v/3-s*z.v-z.N+1-Q-doc-2*K/3 at h₂
  exact ⟨due_of h₁,by linarith only [h₂]⟩

theorem triple_regular (m : ℕ) (hm : m ≤ 3) :
    a + m*K/3 + (if m < 3 then bonusMax-bonusFloor else 0) - (b-o)*s ≤
      w+C+r*z.v/3-s*z.v-z.K+σ := by
  have h := hz.triple.1
  apply le_trans _ h
  refine le_trans ?_ (le_max_right _ _)
  by_cases hl : m < 3
  · rw [ite_eq_left hl]
    have hu : (m:ℚ) ≤ 2 := by exact_mod_cast (show m ≤ 2 by omega)
    have hK := mul_le_mul_of_nonneg_right hu (show 0 ≤ K by decide +kernel)
    linarith only [hK,le_max_right K (2*K/3+bonusMax-bonusFloor)]
  have he : m=3 := by omega
  rw [ite_eq_right hl,he]
  norm_num

theorem triple_irregular :
    K+doc ≤ w+C+r*z.v/3-s*z.v-z.K+σ :=
  (le_max_left _ _).trans hz.triple.1

end Paid
end R65.Rate
