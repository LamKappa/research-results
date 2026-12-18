import RP.SF85.PostCard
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

namespace Tracks
open Clusters
variable {d' : D} {v v' z₀ : V} {w₀ : Finset V} {p₀ : Bool → V}


def activeFirst (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (h : History E) (J : Finset V) :=
  (g.labels P h).filter fun i => 1<g.x P h i ∧ involvedAt g P F T J 3 i

def candidate (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (h : History E) (J J' : Finset V) :=
  J≠J' ∧ ∃ i ∈ activeFirst g P F T h J,owners g P F i={J,J'}

theorem first_live (hc : ActualClock g P F h Y T) (hr : r ∈ T)
    (hu : U ∈ g.active r.old) (hx : 1<g.x P h (word g U))
    (ho : owners g P F (word g U)={J,J'}) (hn : J≠J') (hm : count g P F r J ≤ 3) :
    candidate g P F T h J J' := by
  have hj : J ∈ owners g P F (word g U) := by rw [ho]; exact mem_insert_self ..
  exact ⟨hn,word g U,mem_filter.mpr ⟨appears_public hc hr hu,hx,
    r,hr,U,mem_filter.mpr ⟨hu,hj⟩,rfl,hm⟩,ho⟩

theorem degree (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h) (J : Finset V) :
    (univ.filter (candidate g P F T h J)).card ≤ 2 := by
  let N := univ.filter (candidate g P F T h J)
  let A := activeFirst g P F T h J
  have hl : A.card ≤ 2 := earlier_narrow hc (n:=3) (J:=J) hh
    (fun _ hi => (mem_filter.mp hi).2.1) (fun _ hi => (mem_filter.mp hi).2.2)
  have target (x) (hx : x ∈ N) : ∃ i ∈ A,owners g P F i={J,x} :=
    (mem_filter.mp hx).2.2
  choose! w hw using target
  refine (card_le_card_of_injOn w (fun x hx => (hw _ hx).1) ?_).trans hl
  intro x hx y hy he
  have hs : x ∈ owners g P F (w x) := by rw [(hw _ hx).2]; exact mem_insert_of_mem (mem_singleton_self _)
  rw [he,(hw _ hy).2] at hs
  exact mem_singleton.mp ((mem_insert.mp hs).resolve_left (Ne.symm (mem_filter.mp hx).2.1))

theorem twice {X : Type} [DecidableEq X] (S : Finset X) (d : X) (hm : S.card ≤ 2) :
    ∃ v w,∀ x ∈ S,v=x ∨ w=x := by
  rcases S.eq_empty_or_nonempty with he|⟨v,hv⟩
  · exact ⟨d,d,by simp [he]⟩
  by_cases h : 1 < S.card
  · obtain ⟨w,hw,hn⟩ := exists_mem_ne h v
    have he : ({v,w} : Finset X) = S := eq_of_subset_of_card_le
      (insert_subset hv (singleton_subset_iff.mpr hw)) (by simpa [Ne.symm hn] using hm)
    refine ⟨v,w,?_⟩
    intro x hx
    rw [←he,mem_insert,mem_singleton] at hx
    exact hx.imp Eq.symm Eq.symm
  exact ⟨v,v,fun x hx => .inl (card_le_one.mp (le_of_not_gt h) _ hv _ hx)⟩

theorem first_two (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h) :
    ∃ f₀ f₁ : Finset V → Finset V,∀ J J',candidate g P F T h J J' → f₀ J=J' ∨ f₁ J=J' := by
  choose f₀ f₁ hf using fun J => twice _ J (degree hc hh J)
  exact ⟨f₀,f₁,fun J J' hh => hf J J' (mem_filter.mpr ⟨mem_univ _,hh⟩)⟩
end Tracks
end Season
end Era
end
end R85
