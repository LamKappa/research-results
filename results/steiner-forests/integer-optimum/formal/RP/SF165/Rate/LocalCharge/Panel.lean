import RP.SF165.Ledger.SplitPrice
import RP.SF165.Rate.LocalCharge.Numbers

/-! All positions in an actual side use this one panel. It is derived
from the Round and Model below. No new input to the algorithm is used. -/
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


structure Panel (a : Season.Scene g P F h Y T) (R : Finset D) (L : Supply.ListOf D)
    (s₀ : Mask D → ℚ) (z : Mask D → Rate.Action) (J : Finset V) (c : Ledger.Card D) : Prop where
  hold : Rebate.Hold g P F h T J
  fav : Rebate.Fav g P F h T J
  permits : ∃ t,Permits t (stage a z J)
  prices : ∀ i ∈ otherBasic a J,0 ≤ s₀ i
  diagram : Diagram a R L s₀ z J (sideRows a L J) c
  funds : Firing a R s₀ z J c
  marked : ¬ (stage a z J).plain →
    finalMask g P F T J (L.packet (finalMask g P F T J) Supply.center) ≠ 0
  notice : ∀ i ∈ otherBasic a J,¬ (stage a z J).plain →
    i (L.packet (finalMask g P F T J) Supply.center) ≠ 0 →
    kind g P h s₀ i ≠ .capOrd → earns g P h s₀ z i = true

structure Entry (a : Season.Scene g P F h Y T) (J : Finset V)
    (i : Mask D) (o : Occ V E) : Prop where
  basic : i ∈ otherBasic a J
  atTime : o ∈ timesOf g T i
  ordinary : ¬cheap g P F T o.1 J i

structure Attendee (a : Season.Scene g P F h Y T) (J : Finset V)
    (i : Mask D) (o : Occ V E) : Prop extends Entry a J i o where
  safe : Rebate.Safe g P F h T i

theorem edge_exposed (hx : a.edgeLabel i) (R : Finset D) :
    Ledger.Card.exposed F a.paths R (clip R i) := by
  obtain ⟨e,he,rfl⟩ := hx
  exact ⟨e,he,rfl⟩

omit [DecidableEq D] in
theorem Entry.nontrue (u : Entry a J i o) (hx : ¬a.edgeLabel i) :
    Era.weight g F o ≠ 1 :=
  fun he => hx ((mem_times.mp u.atTime).2 ▸ Brief.true_single a (mem_times.mp u.atTime).1 he)

omit [DecidableEq D] in
theorem Attendee.qualified (u : Attendee a J i o)
    (hx : ¬exceptions g P F h T L J i) :
    Rebate.Support g P F h T J i := by
  obtain ⟨hn,hp⟩ := mem_erase.mp u.basic
  obtain ⟨hl,_,ho⟩ := mem_filter.mp hp
  exact ⟨hl,ho,hn,u.safe,le_of_not_gt (fun h => hx (.inr h))⟩

namespace Panel
variable (C : Panel a R L s₀ z J c)
include C

theorem bound : Ledger.Limits (stage a z J) := by
  obtain ⟨_,hp⟩ := C.permits
  exact limits hp

theorem root : finalRate a z J = 2*(stage a z J).half := by
  rw [finalRate,adjust_on C.fav]
  unfold Plan.half;ring

theorem nonneg : 0 ≤ finalRate a z J := by
  rw [C.root]
  exact mul_nonneg (by norm_num) C.bound.low

theorem maximum : finalRate a z J ≤ 2 := by
  rw [C.root]
  linarith only [half_max C.bound]

theorem active (hi : ¬c.inside (clip R i)) :
    ¬(stage a z J).plain ∧
      Charter F a.paths R (clip R (finalMask g P F T J)) (sponsors a L s₀ z J)
        (sideRows a L J) c := by
  rcases C.diagram with ht|ht
  · exact (hi (ht.2.1 _)).elim
  exact ⟨ht.1,ht.2.2⟩

theorem stable (he : i+j=finalMask g P F T J) :
    c.inside (clip R i) ↔ c.inside (clip R j) := by
  rcases C.diagram with ht|ht
  · exact iff_of_true (ht.2.1 _) (ht.2.1 _)
  exact ht.2.2.stable _ _ (by rw [←map_add,he])

theorem visible (hi : ¬c.inside (clip R i)) (ht : a.edgeLabel i) :
    1/2 ≤ c.light (clip R i) := by
  have hc := (C.active hi).2
  have hn : clip R i ≠ clip R (finalMask g P F T J) := fun he => hi (he.symm ▸ hc.root)
  obtain ⟨e,he,rfl⟩ := ht
  exact hc.visible _ he hn
end Panel

end
end R65.Rate.LocalCharge
