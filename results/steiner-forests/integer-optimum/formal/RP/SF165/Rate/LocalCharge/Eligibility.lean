import RP.SF165.Rate.LocalCharge.Panel

/-! A charged complementary wall is either sponsored in full or not
eligible for sponsorship. Enlarging the ask set by true unpaired words
keeps both cases compatible with any actual three-person side. -/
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


omit [DecidableEq D] tune in
theorem peer (he : i+j=finalMask g P F T J) : partner g P F T J i=j := by
  rw [partner,←he,←add_assoc,Binary.twice,zero_add]

omit [DecidableEq D] tune in
theorem peer_sum (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (i : Mask D) : i+partner g P F T J i=finalMask g P F T J := by
  rw [partner,←add_assoc,Binary.twice,zero_add]

namespace Panel
variable (C : Panel a R L s₀ z J c)
include C

theorem walls (hi : a.edgeLabel i) (hj : a.edgeLabel j) (hn : ¬ c.inside (clip R i))
    (he : i+j=finalMask g P F T J) :
    c.limit (clip R i) ∧ c.limit (clip R j) :=
  (C.active hn).2.paired _ _ (edge_exposed hi R) (edge_exposed hj R)
    (by rw [← map_add,he]) hn

theorem not_earned (u : Attendee a J i o) (hx : ¬exceptions g P F h T L J i)
    (hn : ¬c.inside (clip R i)) (hw : c.wall (clip R i)) :
    earns g P h s₀ z i = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  have hl : i ∈ L.enabled := Classical.byContradiction fun ht => hx (.inl ht)
  have hp : i ∈ Ledger.sponsors a L s₀ z J :=
    mem_filter.mpr ⟨u.basic,u.qualified hx,hl,he⟩
  exact hn ((C.active hn).2.paid _ hp hw)

theorem at_wall (u : Attendee a J i o) (ha : normalAsk a R L s₀ J c i)
    (hw : c.wall (clip R i)) : i (L.packet (finalMask g P F T J) Supply.center)=0 := by
  by_contra hn
  obtain ⟨_,hx,hi,_,hk⟩ := ha
  have hh := C.notice _ u.basic (C.active hi).1 hn hk
  exact Bool.false_ne_true ((C.not_earned u hx hi hw).symm.trans hh)

theorem has_ask (u : Attendee a J i o) (ha : normalAsk a R L s₀ J c i) :
    i ∈ sideRows a L J := by
  have ht := ha.2.2.2.1
  refine mem_filter.mpr ⟨u.basic,ht,?_⟩
  by_cases hm : a.edgeLabel (partner g P F T J i)
  · have hw := C.walls ht hm ha.2.2.1 (peer_sum ..)
    exact .inl (C.at_wall u ha hw.1.1)
  exact .inr hm

theorem cannot_pair (u : Attendee a J i o) (v : Attendee a J j o')
    (ha : normalAsk a R L s₀ J c i) (hb : normalAsk a R L s₀ J c j)
    (he : i+j=finalMask g P F T J) : False := by
  have ht := C.walls ha.2.2.2.1 hb.2.2.2.1 ha.2.2.1 he
  have hi := C.at_wall u ha ht.1.1
  have hj := C.at_wall v hb ht.2.1
  have hh := congrFun he (L.packet (finalMask g P F T J) Supply.center)
  rw [Pi.add_apply,hi,hj,zero_add] at hh
  have hne : finalMask g P F T J (L.packet (finalMask g P F T J) Supply.center) ≠ 0 :=
    C.marked (C.active ha.2.2.1).1
  exact hne hh.symm

end Panel

end
end R65.Rate.LocalCharge
