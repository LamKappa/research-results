import RP.SF165.Rate.LocalCharge.Ordinary

/-! A full half for non-requesters, a half of that for everyone in a
minimal non-singleton family, and nonnegativity even at removed pairs. -/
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

theorem full (u : Entry a J i o) (ha : ¬normalAsk a R L s₀ J c i) :
    (stage a z J).half ≤ amount a R L s₀ z J c o := by
  by_cases hx : exceptions g P F h T L J i
  · rw [u.exception hx]
    exact (half_max C.bound).trans (by norm_num)
  by_cases hn : c.inside (clip R i)
  · exact (u.inside hx hn).ge
  by_cases ht : a.edgeLabel i
  · have hk : kind g P h s₀ i=.capOrd :=
      Classical.byContradiction (fun h => ha ⟨u.basic,hx,hn,ht,h⟩)
    exact C.cap_floor u hx hn ht hk
  exact C.untrue_floor u ⟨u.basic,hx,hn,ht⟩

theorem guaranteed (u : Entry a J i o) :
    (stage a z J).half/2 ≤ amount a R L s₀ z J c o := by
  by_cases ha : normalAsk a R L s₀ J c i
  · exact C.normal_floor u ha
  linarith only [C.full u ha,C.bound.low]

theorem nn (ho : o ∈ book g T) (hi : letter g o ∈ a.pureWords J) :
    0 ≤ amount a R L s₀ z J c o := by
  by_cases he : letter g o=finalMask g P F T J
  · rw [root_paid he]
    exact C.nonneg
  by_cases hm : cheap g P F T o.1 J (letter g o)
  · rw [amount,offerAt,ite_eq_right he,ite_eq_left hm]
    split <;> norm_num
  have u : Entry a J (letter g o) o :=
    ⟨mem_erase.mpr ⟨he,hi⟩,mem_times.mpr ⟨ho,rfl⟩,hm⟩
  exact le_trans (div_nonneg C.bound.low (by norm_num : (0:ℚ) ≤ 2)) (C.guaranteed u)

theorem mark_suffices (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hm : word g U ∈ a.pureWords J)
    (hx : ∃ d,finalMask g P F T J d≠0 ∧ word g U d≠0) :
    finalRate a z J/4 ≤ amount a R L s₀ z J c ⟨r,U⟩ := by
  by_cases he : word g U=finalMask g P F T J
  · rw [root_paid (o:=⟨r,U⟩) he]
    linarith only [C.nonneg]
  obtain ⟨d,hd,h₀⟩ := hx
  have hcheap : ¬cheap g P F T r J (word g U) := fun h => hd (h.2 d h₀)
  have u : Entry a J (word g U) ⟨r,U⟩ :=
    ⟨mem_erase.mpr ⟨he,hm⟩,mem_times.mpr ⟨at_book.mpr ⟨hr,hu⟩,rfl⟩,hcheap⟩
  rw [C.root]
  linarith only [C.guaranteed u]

theorem attendee (hr : r ∈ T) (ha : A ⊆ g.active r.old)
    (hb : ∀ U ∈ A,a.normal r U ∧ owners g P F (word g U)={J})
    (hs : Rebate.Short g A (finalMask g P F T J))
    (hn : 1 < A.card) (hu : U ∈ A) : Attendee a J (word g U) ⟨r,U⟩ := by
  obtain ⟨hl,ho⟩ := hb U hu
  have hi := basic_private a hr (ha hu) hl ho
  refine ⟨⟨mem_erase.mpr ⟨no_roots hs hn hu,hi⟩,
    mem_times.mpr ⟨at_book.mpr ⟨hr,ha hu⟩,rfl⟩,priceable ha hs hu⟩,?_⟩
  exact Rebate.safe a.clock a.history a.minimal C.hold C.fav hr (ha hu) ho
    (Rebate.reaches ha hs hu)

end Panel

end
end R65.Rate.LocalCharge
