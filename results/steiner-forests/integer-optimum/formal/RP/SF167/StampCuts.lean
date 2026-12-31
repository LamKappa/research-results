import RP.SF167.Stamped
namespace R67.Net
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E}
    {p q e : E} {l : V → Bit} {s : E → Mask D}

namespace Two
variable (h : g.Two P F l p q)
include h
omit [DecidableEq V] [Fintype D] in
theorem diff : p ≠ q := fun he => h.distinct (congrArg _ he)
omit [DecidableEq V] [Fintype D] in
theorem equal_edges : g.crossingSet F l = {p,q} := by
  ext i
  simp only [crossingSet,mem_filter,mem_insert,mem_singleton]
  refine ⟨fun hi => ?_,?_⟩
  · by_contra! ht
    exact hi.2 (h.unique _ hi.1 ht.1 ht.2)
  rintro (rfl|rfl)
  · exact h.left
  exact h.right

omit [DecidableEq V] [Fintype D] in
theorem full : g.width F l = 2 ∧ Set.InjOn (g.owner P F) (g.crossingSet F l) := by
  rw [width,h.equal_edges]
  refine ⟨by simp [h.diff],?_⟩
  intro i hi j hj he
  simp only [SetLike.mem_coe,mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | rfl | exact (h.distinct he).elim | exact (h.distinct he.symm).elim

omit [DecidableEq V] in
theorem other {u v : Mask D} (h₁ : u ≠ v)
    (hu : ∃ i ∈ F, s i = u ∧ g.jump l i ≠ 0)
    (hv : ∃ i ∈ F, s i = v ∧ g.jump l i ≠ 0)
    (he : e ∈ F) (hp : g.jump l e ≠ 0) : s e = u ∨ s e = v := by
  obtain ⟨a,ha,rfl,hₐ⟩ := hu
  obtain ⟨b,hb,rfl,hb'⟩ := hv
  have hi : a ≠ b := fun he => h₁ (congrArg s he)
  have H : ({a,b} : Finset E) ⊆ g.crossingSet F l :=
    insert_subset (mem_filter.mpr ⟨ha,hₐ⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb,hb'⟩))
  have hh : ({a,b} : Finset E) = g.crossingSet F l :=
    eq_of_subset_of_card_le H (by rw [h.equal_edges];simp [hi,h.diff])
  have h' := (hh.symm ▸ (show e ∈ g.crossingSet F l from mem_filter.mpr ⟨he,hp⟩) :
    e ∈ ({a,b} : Finset E))
  simpa only [mem_insert,mem_singleton] using
    (show s e ∈ ({s a,s b} : Finset (Mask D)) from by
      simp only [mem_insert,mem_singleton] at h' ⊢
      exact h'.imp (congrArg s) (congrArg s))
end Two
end
end R67.Net

namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

abbrev allSingle (g : Net V E D) (F : Finset E) (T : Finset (Era V E)) :=
  g.singles F recordOf (book g T)
abbrev allMixed (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) :=
  g.multiEvents P F recordOf (book g T)
abbrev allPairs (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) :=
  g.twoAt P F recordOf (book g T)

def flatRate (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (key : Mask D → D) :=
  letterPay (book g T) (allSingle g F T) (allMixed g P F T) (g.word recordOf)
    (Net.duration recordOf) (fun _ => 4/3) key (allPairs g P F T)

def cash (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (key : Mask D → D) (x : Occ V E → Mask D → ℚ) (i : Mask D) :=
  flatRate g P F T key i + ∑ b ∈ book g T,x b i

variable {b : Occ V E} {key : Mask D → D}
theorem pair_to_mixed (hb : b ∈ allPairs g P F T i) :
    b ∈ allMixed g P F T ∧ g.word recordOf b = i := by
  obtain ⟨hb',he⟩ := mem_filter.mp hb
  obtain ⟨ha,e,f,hh⟩ := mem_filter.mp hb'
  exact ⟨mem_filter.mpr ⟨ha,hh.full.1.ge,hh.full.2⟩,he⟩

theorem pointer_cost (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)
    (hk : Latest g P h key) (hi : i ≠ 0) :
    offKey (book g T) (g.word recordOf) (Net.duration recordOf) key i +
       g.publicTime P h i = 2*g.lastVisit P h i := by
  rw [←read_time hc,(hk _ hi).2]
  exact (fiber_off _ _ _ _ (hk _ hi).1).trans (read_names hc hh _)

end
end R67.Era
