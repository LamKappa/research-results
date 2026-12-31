import RP.SF165.Rate.LocalCharge.Minimum
import RP.SF165.Rate.LocalCharge.Eligibility

/-! All three public identities are checked, even if some current
occurrences are not single crossings. -/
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

theorem quote (u : Attendee a J i o) (ha : normalAsk a R L s₀ J c i) :
    Quote c (stage a z J) (clip R i) (amount a R L s₀ z J c o) := by
  have hn := ha.2.2.1
  have ht := ha.2.2.2.1
  obtain ⟨_,hd,hr⟩ := (C.active hn).2.nonneg (clip R i)
  exact (C.basic u.toEntry ha).quote C.bound (C.prices _ u.basic)
    (C.visible hn ht) hd hr (C.not_earned u ha.2.1 hn)
    (C.funds.single i u.basic hn o u.atTime)

theorem normal_three (u : Attendee a J i o) (v : Attendee a J j o') (t : Attendee a J k o'')
    (ha : normalAsk a R L s₀ J c i) (hb : normalAsk a R L s₀ J c j)
    (hd : normalAsk a R L s₀ J c k) (he : i+(j+k)=finalMask g P F T J) :
    finalRate a z J ≤ amount a R L s₀ z J c o+
      (amount a R L s₀ z J c o'+amount a R L s₀ z J c o'') := by
  have hc := (C.active ha.2.2.1).2
  have hs : clip R i + clip R j + clip R k = clip R (finalMask g P F T J) := by
    rw [← map_add,← map_add,add_assoc,he]
  have ht := hc.three _ (C.has_ask u ha) _ (C.has_ask v hb) _ (C.has_ask t hd)
    (edge_exposed ha.2.2.2.1 R) (edge_exposed hb.2.2.2.1 R) (edge_exposed hd.2.2.2.1 R)
    ha.2.2.1 hb.2.2.1 hd.2.2.1 hs
  rw [C.root]
  exact (C.quote u ha).three (C.quote v hb) (C.quote t hd) ht

theorem three (u : Attendee a J i o) (v : Attendee a J j o') (t : Attendee a J k o'')
    (he : i+(j+k)=finalMask g P F T J) :
    finalRate a z J ≤ amount a R L s₀ z J c o+
      (amount a R L s₀ z J c o'+amount a R L s₀ z J c o'') := by
  by_cases ha : normalAsk a R L s₀ J c i
  · by_cases hb : normalAsk a R L s₀ J c j
    · by_cases hd : normalAsk a R L s₀ J c k
      · exact C.normal_three u v t ha hb hd he
      linarith only [C.root,C.guaranteed u.toEntry,C.guaranteed v.toEntry,C.full t.toEntry hd]
    linarith only [C.root,C.guaranteed u.toEntry,C.full v.toEntry hb,C.guaranteed t.toEntry]
  linarith only [C.root,C.full u.toEntry ha,C.guaranteed v.toEntry,C.guaranteed t.toEntry]

end Panel

end
end R65.Rate.LocalCharge
