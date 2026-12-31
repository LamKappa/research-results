import RP.SF165.Ledger.Lead
namespace R65.Ledger.Rails
noncomputable section
open R67 R67.Era R67.Era.Season R67.Era.Season.Tracks R67.Clusters Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {Y s t : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {J J' K L U C : Finset V} {i : Mask D} {d : D}
    {p : Finset V → D} {u v w : Bool}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)

def limitTracks (V : Type) [Fintype V] := Fintype.card (Finset V)
def trace (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (p : Finset V → D) :=
  raw g P F T (wire g P F T p) (limitTracks V)

variable (hp : Last g P F T p)

theorem quota (g : Net V E D) (P F : Finset E) (r : Era V E) (J : Finset V) :
    count g P F r J ≤ limitTracks V := card_le_univ _

include hc hh hp
def program : Diary (Finset V) where
  age := age g P F T
  nonneg := age_nn g P F T
  tie := (guarded hc hh).tie
  hit := trace g P F T p
  seen := carry g P F T (wire g P F T p) (limitTracks V)
  mark := (guarded hc hh).mark
  apart := fun _ _ _ _ _ h => h.1
  flip := fun _ _ _ _ _ h => flip h
  openAt := fun _ _ _ _ _ h => open_at hc h
  retain := fun _ _ _ _ _ h _ hr he => retains hc h hr he.le
  hold := fun _ _ _ _ _ _ hs h _ hr he => h _ hr (hs.trans_lt he)
  join := fun _ _ _ _ _ _ _ _ h h₁ h₂ => through (aligned hc hp) h h₁ h₂
  coincide := by
    intro s t J i K j L k hs ht h₁ h₂
    obtain ⟨_,r,hr,rfl,_,_,U,hu,h₃,h₄,_⟩ := h₂
    exact coupled hc hp hr hu h₃ ht h₁.1 ((retains hc h₁ hr hs).2.2.symm.trans h₄)
  compete := by
    intro s t J i K j L k hs ht h₁ h₂ h₃
    obtain ⟨_,r,hr,rfl,_,_,U,hu,h₄,h₅,_⟩ := h₂
    exact coupled hc hp hr hu h₄ ht h₃ ((h₁ _ hr hs).2.2.symm.trans h₅)
  due := (guarded hc hh).due
  unique := (guarded hc hh).unique
  prior := by
    intro s t J i K j L hs ht h₁ h₂
    obtain ⟨_,hm⟩ := h₂
    exact before hc hp (u:=i) (v:=j) hm ht h₁.1
      (fun _ hr he => (retains hc h₁ hr (hs.trans_eq he.symm)).2.2)
  track := by
    intro s t J i K j L hs ht h₁ h₂ hm
    obtain ⟨_,h⟩ := hm
    exact before hc hp (u:=i) (v:=j) h ht h₂
      (fun _ hr he => (h₁ _ hr (hs.trans_eq he.symm)).2.2)
  after := by
    intro s t J i K j L hs hm h
    obtain ⟨_,hm⟩ := hm
    obtain ⟨_,r,hr,rfl,hJ,_,U,_,h₂,h₃,_⟩ := h
    have hk := after hc hp hm hr hs hJ.1 i
    rw [h₃,h₂] at hk
    exact (mem_singleton.mp ((mem_insert.mp hk).resolve_left (Ne.symm hm.diff))).symm

def family : Diary.Supplement (program hc hh hp) (future g P F T) where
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

end
end R65.Ledger.Rails
