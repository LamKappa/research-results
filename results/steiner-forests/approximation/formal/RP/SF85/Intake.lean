import RP.SF85.ValueTransfer
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

open Rates (β)
namespace Board

open Rates (Plan γ N N₅)


def triples (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :=
  univ.filter fun i => 0<seenAt g P F T J 3 i

def smallerRows (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :=
  (univ.erase (finalMask g P F T J)).filter fun i => 0<budgetPlaces g P F T J i

omit tune in
theorem count_positive {X : Type} (S : Finset X) (f : X → ℕ) :
    (S.filter fun x => 0<f x).card ≤ ∑ x ∈ S,f x := by
  calc
    _ = ∑ _ ∈ S.filter (fun x => 0<f x),(1:ℕ) := by simp
    _ ≤ _ := by rw [sum_filter];exact sum_le_sum fun x _ => by split <;> omega

omit tune in
theorem triples_size (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :
    (triples g P F T J).card ≤ 3 :=
  (count_positive univ (seenAt g P F T J 3)).trans (seen_bound g P F T J 3)

theorem others_size (a : Scene g P F h Y T) (he : ever g P F T J 2) :
    (smallerRows g P F T J).card ≤ 4 :=
  (count_positive ..).trans (a.seats_four he)

omit tune in
theorem no_last (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :
    finalMask g P F T J ∉ smallerRows g P F T J := fun h =>
  (mem_erase.mp (mem_filter.mp h).1).1 rfl

theorem seen_pure (a : Scene g P F h Y T) {n : ℕ} (hn : n≤4)
    (hx : 0 < seenAt g P F T J n i) :
    a.basic i ∧ owners g P F i={J} := by
  unfold seenAt at hx
  split at hx
  next he =>
    obtain ⟨hr,hs,h₀⟩ := he.choose_spec
    obtain ⟨U,hw⟩ := card_pos.mp hx
    obtain ⟨hu,rfl⟩ := mem_filter.mp hw
    have ho := a.singleton_owner hr hu hs
    exact ⟨a.root_pure hr hu ho (.inr (h₀.trans_le hn)),ho⟩
  omega

theorem triples_origin (a : Scene g P F h Y T) (J : Finset V) :
    origin g P F h J (triples g P F T J) := by
  have ht (i) (hi : i ∈ triples g P F T J) :=
    seen_pure a (show 3 ≤ 4 by decide) (mem_filter.mp hi).2
  exact ⟨fun _ hi => a.visible (ht _ hi).1,fun _ hi => (ht _ hi).2⟩

theorem other_pure (a : Scene g P F h Y T)
    (hi : i ∈ smallerRows g P F T J) :
    a.basic i ∧ owners g P F i={J} := by
  rcases lt_max_iff.mp (mem_filter.mp hi).2 with hy|hy
  · exact seen_pure a le_rfl hy
  exact seen_pure a (by decide : 3≤4) hy

theorem rest_origin (a : Scene g P F h Y T) (J : Finset V) :
    origin g P F h J (smallerRows g P F T J) :=
  ⟨fun _ hi => a.visible (other_pure a hi).1,fun _ hi => (other_pure a hi).2⟩

theorem last_origin (a : Scene g P F h Y T) (he : ever g P F T J 2) :
    origin g P F h J {finalMask g P F T J} := by
  refine ⟨singleton_subset_iff.mpr (a.visible (a.root_final he)),?_⟩
  intro i hi
  rw [mem_singleton] at hi
  exact hi.symm ▸ a.final_owner he

theorem seen_any (a : Scene g P F h Y T) (hr : r ∈ T)
    (hu : U ∈ traffic g P F r J) (hs : soloNow g P F r J)
    {n : ℕ} (hn : count g P F r J=n) : 0 < seenAt g P F T J n (word g U) := by
  rw [a.at_level hr hs hn]
  exact card_pos.mpr ⟨U,mem_filter.mpr ⟨hu,rfl⟩⟩

theorem in_rest (a : Scene g P F h Y T) (hr : r ∈ T)
    (hu : U ∈ traffic g P F r J) (hs : soloNow g P F r J)
    (hn : count g P F r J=3 ∨ count g P F r J=4)
    (hx : word g U≠finalMask g P F T J) :
    word g U ∈ smallerRows g P F T J := by
  refine mem_filter.mpr ⟨mem_erase.mpr ⟨hx,mem_univ _⟩,lt_max_iff.mpr ?_⟩
  rcases hn with h|h
  · exact .inr (seen_any a hr hu hs h)
  exact .inl (seen_any a hr hu hs h)

end Board
end Scene
end Season
end Era
end
end R85
