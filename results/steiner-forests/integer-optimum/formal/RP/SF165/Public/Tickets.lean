import RP.SF165.Public.Names
namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode Tempo.Sweep
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {g : Net V E D} {P Q I F : Finset E} {h : History E} {s t : ℚ}
  {w : E → ℚ} {x y z : V} {d e f : D} {S U B : Finset V} {i : E}
  {l : List (Line E)} {ρ : D → ℕ} {p : V → ℚ}

def beside (g : Net V E D) (x : V) (d : D) :=
  x = (g.ask d).1 ∨ x = (g.ask d).2

def Stable (g : Net V E D) (ρ : D → ℕ) (P : Finset E) : Prop :=
  Function.Injective ρ ∧ ∀ {d e}, ρ d ≤ ρ e → openAt g P d → openAt g P e

omit [DecidableEq V] [Fintype V] in
theorem incident (hb : beside g x d) (ho : openAt g P d) : g.pending P x := by
  have a : g.openPair P (g.ask d).1 (g.ask d).2 := ⟨ho,d,Or.inl rfl⟩
  rcases hb with rfl|rfl
  · exact ⟨_,a⟩
  · exact ⟨_,g.open_flip a⟩

omit [DecidableEq V] [Fintype V] in
theorem pending (hx : g.pending P x) : ∃ d, beside g x d ∧ openAt g P d := by
  obtain ⟨y,hn,d,hd|hd⟩ := hx
  · refine ⟨d,Or.inl (by rw [hd]),?_⟩
    simpa only [openAt,hd] using hn
  · refine ⟨d,Or.inr (by rw [hd]),?_⟩
    simpa only [openAt,hd] using (show ¬ g.walk P y x from fun he => hn (g.walk_symm he))

omit [DecidableEq V] [Fintype V] in
theorem shared (ho : openAt g P d) (ha : beside g x d) (hb : beside g y d)
    (hw : g.walk P x y) : x = y := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · rfl
  · exact False.elim (ho hw)
  · exact False.elim (ho (g.walk_symm hw))
  · rfl

variable [Fintype D]

def pile (g : Net V E D) (ρ : D → ℕ) (x : V) :=
  univ.filter fun e => ∃ d, beside g x d ∧ ρ e ≤ ρ d
def rank (g : Net V E D) (ρ : D → ℕ) (x : V) := (pile g ρ x).card

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
theorem mem_pile : d ∈ pile g ρ x ↔ ∃ e, beside g x e ∧ ρ d ≤ ρ e := by simp [pile]

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
theorem match_name (hm : rank g ρ x ≤ rank g ρ y) (hx : beside g x d) :
    ∃ e, beside g y e ∧ ρ d ≤ ρ e := by
  by_contra hn
  refine not_lt_of_ge hm (card_lt_card (show pile g ρ y ⊂ pile g ρ x from ⟨?_,?_⟩))
  · intro e he
    obtain ⟨f,hf,hl⟩ := mem_pile.mp he
    exact mem_pile.mpr ⟨d,hx,hl.trans (le_of_not_ge fun h => hn ⟨f,hf,h⟩)⟩
  · exact fun h => hn (mem_pile.mp (h (mem_pile.mpr ⟨_,hx,le_rfl⟩)))

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
theorem lead_of_name (hy : beside g y d) (hm : ∀ e, beside g x e → ρ e ≤ ρ d) :
    rank g ρ x ≤ rank g ρ y := by
  apply card_le_card
  intro e he
  obtain ⟨f,hf,hl⟩ := mem_pile.mp he
  exact mem_pile.mpr ⟨d,hy,hl.trans (hm f hf)⟩

omit [DecidableEq E] [DecidableEq V] [Fintype V] in
theorem best (ρ : D → ℕ) (hs : beside g x d) :
    ∃ e, beside g x e ∧ ∀ f, beside g x f → ρ f ≤ ρ e := by
  obtain ⟨e,he,hm⟩ := exists_max_image (univ.filter (beside g x)) ρ
    ⟨d,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
  exact ⟨e,(mem_filter.mp he).2,fun f hf => hm f (mem_filter.mpr ⟨mem_univ _,hf⟩)⟩

omit [DecidableEq V] [Fintype V] in
theorem up (ha : Stable g ρ P) (hx : g.pending P x)
    (hm : rank g ρ x ≤ rank g ρ y) : g.pending P y := by
  obtain ⟨d,hd,ho⟩ := pending hx
  obtain ⟨e,he,hl⟩ := match_name hm hd
  exact incident he (ha.2 hl ho)

omit [DecidableEq V] [Fintype V] in
theorem tie (ha : Stable g ρ P) (hx : g.pending P x)
    (he : rank g ρ x = rank g ρ y) (hw : g.walk P x y) : x = y := by
  obtain ⟨d,hd,ho⟩ := pending hx
  obtain ⟨e,hb,hm⟩ := best ρ hd
  obtain ⟨f,hf,hl⟩ := match_name he.le hb
  obtain ⟨j,hj,hj'⟩ := match_name he.ge hf
  have hef : e = f := ha.1 (le_antisymm hl (hj'.trans (hm _ hj)))
  subst f
  exact shared (ha.2 (hm _ hd) ho) hb hf hw

end
end R65.Public
