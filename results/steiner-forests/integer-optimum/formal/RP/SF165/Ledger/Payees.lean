import RP.SF165.Sale.Constants
import RP.SF167.AutomaticRefund
import RP.SF167.LocalPivot

/-! Who can draw from each crossing. Eligibility is a property of the
fixed comparison, before examining a grade or testing any prices. -/
namespace R65.Rebate
open R67 R67.Era Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D} {b : Occ V E} {e : E}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hf : g.Minimal P F) (hs : g.Routing P F s)

def Hold (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E)) (J : Finset V) :=
  lastAlone g P F T J ∧ Cfg.δ * age g P F T J ≤ g.publicTime P h (finalMask g P F T J)

def Fav (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E)) (J : Finset V) :=
  Pricing.priority g P h (finalMask g P F T J) = true

def Safe (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E)) (i : Mask D) :=
  ∀ j, (allPairs g P F T j).Nonempty → Pricing.priority g P h j = true →
    ∀ d,j d ≠ 0 → i d = 0

def Support (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (J : Finset V) (i : Mask D) :=
  i ∈ g.labels P h ∧ owners g P F i = {J} ∧ i ≠ finalMask g P F T J ∧
    Safe g P F h T i ∧ Sale.tiny * age g P F T J ≤ g.publicTime P h i

def Direct (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V)
    (i : Mask D) :=
  owners g P F i = {J} ∧ i ≠ finalMask g P F T J ∧
    Season.timely g P F T (fun _ => Supply.Grades.mStar) J i

/-- Separate crossings may have two active owners sharing the same dollar.
At a pure crossing the two directions are distinct real-edge payments.
The two-owner three-crossing case is not in allMixed. The sole edge of
an eligible two-seat owner carries its actual last word (C10 §3). -/
def Source (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (J : Finset V) (b : Occ V E) (i : Mask D) :=
  ((b ∈ allMixed g P F T ∨
      (owners g P F (word g b.2)).card=2 ∧ g.width F (Net.tag b.2)=3 ∧
      g.width (tree g P F J) (Net.tag b.2)=1 ∧ J ∈ owners g P F (word g b.2)) ∧
    g.width F (Net.tag b.2) ≤ 3 ∧ i = finalMask g P F T J ∧
    (count g P F b.1 J = 2 ∨ (g.width F (Net.tag b.2)=2 ∧ Fav g P F h T J))) ∨
  (g.width F (Net.tag b.2)=2 ∧ Fav g P F h T J ∧
    ((i = finalMask g P F T J ∧ Direct g P F T J (word g b.2)) ∨
     (word g b.2 = finalMask g P F T J ∧ Support g P F h T J i)))

def Receives (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (s : E → Mask D) (b : Occ V E) (i : Mask D) :=
  (∃ e ∈ g.crossingSet F (Net.tag b.2), s e = i) ∧
  ∃ J, Hold g P F h T J ∧ Source g P F h T J b i

include hc in
theorem last (hp : Hold g P F h T J) : LastSeat g P F T J := by
  obtain ⟨⟨r,hr,hp,h₂⟩,_⟩ := hp
  obtain ⟨U,hu⟩ := card_pos.mp (private_iff.mp hp).1
  have ho := oneAt hc hr hp hu
  exact ⟨r,hr,U,(mem_filter.mp hu).1,ho,h₂,terminal hc hr hu ho h₂⟩

theorem private_source (ha : Source g P F h T J b i) :
    i = finalMask g P F T J ∨ Support g P F h T J i := by
  rcases ha with ha|⟨_,_,⟨ha,_⟩|⟨_,hb⟩⟩
  · exact Or.inl ha.2.2.1
  · exact Or.inl ha
  exact Or.inr hb

include hc in
theorem private_row (ha : Hold g P F h T J) (he : Source g P F h T J b i) :
    owners g P F i = {J} ∧ i ∈ g.labels P h := by
  rcases private_source he with rfl|hx
  · exact ⟨last_private (last hc ha),last_posted hc (last hc ha)⟩
  exact ⟨hx.2.1,hx.1⟩

include hc hh hf hs in
theorem consistent (hu : b ∈ allPairs g P F T j) (hj : Pricing.priority g P h j = true)
    (hj' : j d ≠ 0) (hd : i d ≠ 0) {t : Occ V E} (hx : Receives g P F h T s t i) :
    ∃ e ∈ g.crossingSet F (Net.tag b.2), s e = i := by
  obtain ⟨_,J,hJ,he⟩ := hx
  rcases private_source he with rfl|hi
  · exact same_last hc hh hf hs (last hc hJ) hu hj hd hj'
  · exact (hd (hi.2.2.2.1 j ⟨b,hu⟩ hj _ hj')).elim

end
end R65.Rebate
