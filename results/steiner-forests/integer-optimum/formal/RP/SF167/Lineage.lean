import RP.SF167.ProtectedArc
import RP.SF167.LaterNeighbor
import RP.SF167.AutomaticRefund
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

namespace Season.Tracks
open Clusters
variable {p : Tour V} {K : Finset V}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)

def linked (g : Net V E D) (T : Finset (Era V E)) (t : ℚ) (J K : Finset V) :=
  ∀ r ∈ T,t < r.finish → chamber g r J=chamber g r K

def future (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J K : Finset V) :=
  linked g T (age g P F T J) J K ∧
  ∃ r ∈ T,age g P F T J < r.finish ∧ privateTime g P F r K

include hc in
theorem requested (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ho : owners g P F (word g U)={J,K}) (hne : J ≠ K)
    (hk : lastAlone g P F T K) (h₁ : 2<count g P F r K) : future g P F T J K := by
  have hs := same_room hc hr hu ho
  have h₂ := owner_age hc hr (active_at (J:=J) (by rw [ho];simp) hu)
  obtain ⟨q,hq,hp,he⟩ := hk
  have ht : r.finish < q.finish := by
    by_contra! hn
    have hd : count g P F r K ≤ count g P F q K := count_mono (hc.nested hq hr hn).1
    exact h₁.not_ge (hd.trans_eq he)
  have hm := meet_stays hc hr hq ht.le hs
  refine ⟨fun z hz hz' => meet_stays hc hr hz (h₂.trans hz'.le) hs,q,hq,?_,hp⟩
  exact lt_of_not_ge fun ht => hne ((private_iff.mp hp).2 J ((age_test hc hq).mpr ht) hm)

include hc in
theorem later_owner (hx : future g P F T J K) : age g P F T J < age g P F T K := by
  obtain ⟨_,r,hr,ht,hp⟩ := hx
  exact ht.trans_le (owner_age hc hr (private_iff.mp hp).1)

include hc in
theorem unique_later (hx : future g P F T J K) (hy : future g P F T J J') : K=J' := by
  obtain ⟨h₁,r,hr,ht,hp⟩ := hx
  obtain ⟨h₂,q,hq,hu,hv⟩ := hy
  rcases le_total r.finish q.finish with h|h
  · have hy := (age_test (J:=J') hc hr).mpr (h.trans (owner_age hc hq (private_iff.mp hv).1))
    exact ((private_iff.mp hp).2 J' hy ((h₂ r hr ht).symm.trans (h₁ r hr ht))).symm
  have hk := (age_test (J:=K) hc hq).mpr (h.trans (owner_age hc hr (private_iff.mp hp).1))
  exact (private_iff.mp hv).2 K hk ((h₁ q hq hu).symm.trans (h₂ q hq hu))

include hc in
theorem propagate (hx : future g P F T J K) (hn : K ≠ J') (he : age g P F T J ≤ age g P F T J')
    (hl : linked g T (age g P F T J) J J') : future g P F T J' K := by
  obtain ⟨h₁,r,hr,ht,hp⟩ := hx
  refine ⟨fun q hq hu => (hl q hq (he.trans_lt hu)).symm.trans (h₁ q hq (he.trans_lt hu)),r,hr,?_,hp⟩
  exact lt_of_not_ge fun h => hn ((private_iff.mp hp).2 J' ((age_test hc hr).mpr h)
    ((hl r hr ht).symm.trans (h₁ r hr ht))).symm

def family (hp : traces g P F T p) :
    Diary.Supplement (book hc hp (show 2 ≤ 3 by decide) (guarded hc hh)) (future g P F T) where
  joined := linked g T
  persists := fun h₁ h₂ _ hr h₃ => h₂ _ hr (h₁.trans_lt h₃)
  through := fun h₁ h₂ _ hr h₃ => (h₁ _ hr h₃).trans (h₂ _ hr h₃)
  hit := by
    rintro t J b K a ⟨_,r,hr,rfl,_,_,U,hu,ho,_⟩ q hq ht
    exact meet_stays hc hr hq ht.le (same_room hc hr hu ho)
  lead := by
    rintro J K ⟨t,i,hi⟩ q hq ht
    have hl := (Interest.ordering hc hi).1
    obtain ⟨r,hr,he,hd⟩ := hi.double
    obtain ⟨U,hU⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) hd)
    obtain ⟨hu,ho⟩ := mem_filter.mp hU
    exact meet_stays hc hr hq (he.trans_le (hl.trans ht.le)) (same_room hc hr hu (ho ▸ hi.whom))
  later := later_owner hc
  unique := unique_later hc
  pass := propagate hc

def contacts (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (J K : Finset V) :=
  extra g P F h T J K ∨ future g P F T J K

include hc hh in
theorem sparse_family [Nonempty V] : Thin univ (contacts g P F h T) := by
  obtain ⟨w⟩ := coordinated hc
  have hb := w.ready (fun _ => false)
  apply ((family hc hh hb).thin_three univ).weaken
  exact fun _ _ _ _ _ he => .inl (he.imp_left (on_record hc hh hb))

end Season.Tracks
end
end R67.Era
