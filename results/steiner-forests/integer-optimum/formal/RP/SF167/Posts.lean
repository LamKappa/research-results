import RP.SF167.MixedSource
namespace R67.Era.Season.Scene
open Finset Parcel
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype E] [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    [tune : Precision] {a : Scene g P F h Y T} {cfg : Setup}
    {A : Price.Atlas} {i j z : Mask D} {J K U W C : Finset V} {t q : Era V E}
    {b : Occ V E} {d : D} {e : E}
namespace Brief
variable (B : Brief a cfg A)


def sites (g : Net V E D) (P F : Finset E) (b : Occ V E) :=
  owners g P F (letter g b)
def smallSites (g : Net V E D) (P F : Finset E) (b : Occ V E) :=
  (sites g P F b).filter (low g P F b.1)
def faces (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (b : Occ V E) := (smallSites g P F b).filter (chosenLast g P F h T)
def future (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (b : Occ V E) := (sites g P F b).filter (longWait g P F h T b.1)
def activeSites (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (b : Occ V E) := (sites g P F b).filter (chosenLast g P F h T)
def isolated (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (b : Occ V E) := (sites g P F b).filter (fun J => ¬chosenLast g P F h T J)
abbrev m₀ (g : Net V E D) (P F : Finset E) (b : Occ V E) := (smallSites g P F b).card
abbrev j₀ (_a : Scene g P F h Y T) (b : Occ V E) := (faces g P F h T b).card
abbrev e₀ (_a : Scene g P F h Y T) (b : Occ V E) := (future g P F h T b).card
abbrev u₀ (_a : Scene g P F h Y T) (b : Occ V E) := (isolated g P F h T b).card
abbrev c₀ (_a : Scene g P F h Y T) (b : Occ V E) := (activeSites g P F h T b).card

omit [Fintype E] [DecidableEq D] tune in
theorem at_face : J ∈ faces g P F h T b ↔
    J ∈ owners g P F (letter g b) ∧ low g P F b.1 J ∧ chosenLast g P F h T J := by
  simp [faces,smallSites,sites,and_assoc]
omit [Fintype E] [DecidableEq D] tune in
theorem after_face : J ∈ future g P F h T b ↔
    J ∈ owners g P F (letter g b) ∧ 2 < count g P F b.1 J ∧ chosenLast g P F h T J := mem_filter
omit [Fintype E] [DecidableEq D] tune in
theorem active_site (hb : b ∈ book g T) :
    activeSites g P F h T b=faces g P F h T b ∪ future g P F h T b := by
  ext J
  rw [mem_union,at_face,after_face,activeSites,mem_filter]
  constructor
  · rintro ⟨hJ,hc⟩
    rcases (owner_here hb hJ).eq_or_lt with hx|hx
    · exact Or.inl ⟨hJ,hx.symm,hc⟩
    exact Or.inr ⟨hJ,hx,hc⟩
  rintro (⟨hJ,_,hc⟩|⟨hJ,_,hc⟩) <;> exact ⟨hJ,hc⟩

omit [Fintype E] [DecidableEq D] tune in
theorem diff_posts : Disjoint (faces g P F h T b) (future g P F h T b) := by
  apply disjoint_left.mpr
  intro J hj he
  exact (after_face.mp he).2.1.ne (at_face.mp hj).2.1.symm

omit [Fintype E] [DecidableEq D] in
theorem site_counts (a : Scene g P F h Y T) (hb : b ∈ book g T) :
    m₀ g P F b ≤ nc g P F b ∧ j₀ a b ≤ m₀ g P F b ∧
    e₀ a b ≤ 1 ∧ m₀ g P F b + e₀ a b ≤ nc g P F b ∧
    c₀ a b=j₀ a b+e₀ a b ∧ c₀ a b+u₀ a b=nc g P F b := by
  obtain ⟨ht,hu⟩ := at_book.mp hb
  refine ⟨card_filter_le ..,card_filter_le ..,one_future a.clock ht (beneath a.clock ht hu),
    ?_,?_,card_filter_add_card_filter_not ..⟩
  · have hd : Disjoint (smallSites g P F b) (future g P F h T b) := by
      apply disjoint_left.mpr
      intro J hj he
      exact (after_face.mp he).2.1.ne (mem_filter.mp hj).2.symm
    rw [m₀,e₀,←card_union_of_disjoint hd]
    exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  rw [c₀,active_site hb,card_union_of_disjoint diff_posts]

omit [Fintype E] [DecidableEq D] in
theorem indistinct (a : Scene g P F h Y T) (hb : b ∈ book g T)
    (hk : ¬a.known (letter g b)) :
    ¬standard a b ∧ m₀ g P F b < nc g P F b ∧ ∃ J, foreign a J (letter g b) := by
  obtain ⟨ht,hu⟩ := at_book.mp hb
  obtain ⟨J,hJ,hf⟩ : ∃ J ∈ owners g P F (letter g b),¬timely g P F T a.cap J (letter g b) := by
    exact Classical.byContradiction fun hn => hk fun J hJ => Classical.byContradiction fun he => hn ⟨J,hJ,he⟩
  refine ⟨fun hs => hk (a.ordinary_group ht hu hs).1,?_,J,hJ,hf⟩
  exact lt_of_not_ge fun h => hf (owner_timely a hb
    (mem_filter.mp (show J ∈ smallSites g P F b from
      (show smallSites g P F b=owners g P F (letter g b) from
        eq_of_subset_of_card_le (filter_subset ..) h).symm ▸ hJ)).2)

end Brief
end
end R67.Era.Season.Scene
