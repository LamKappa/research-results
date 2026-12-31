import RP.SF167.ExitEdge
import RP.SF167.RaiseLinks
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

def routesTo (Q : Finset E) (X U : Finset V) :=
  ∀ x ∈ X,g.connectedTo Q U x

structure Grove (Q : Finset E) (X U : Finset V) : Prop where
  reach : g.routesTo Q X U
  best : ∀ R,g.routesTo R X U → g.bill Q ≤ g.bill R
  minimal : ∀ e ∈ Q,¬g.routesTo (Q.erase e) X U

omit [Fintype V] [DecidableEq V] in
theorem grove [Fintype E] (hh : g.routesTo H X U) : ∃ G,g.Grove G X U := by
  let s := univ.filter fun F => g.routesTo F X U
  obtain ⟨F,hf,hmin⟩ := exists_min_image s g.bill ⟨H,mem_filter.mpr ⟨mem_univ _,hh⟩⟩
  let t := F.powerset.filter fun R => g.routesTo R X U
  obtain ⟨G,hg,hm⟩ := exists_min_image t card ⟨F,mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _),(mem_filter.mp hf).2⟩⟩
  have hs := mem_powerset.mp (mem_filter.mp hg).1
  exact ⟨G,(mem_filter.mp hg).2,
    fun J hj => (g.bill_mono hs).trans (hmin J (mem_filter.mpr ⟨mem_univ _,hj⟩)),
    fun e he hn => (hm _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans hs),hn⟩)).not_gt (card_lt_card (erase_ssubset he))⟩

omit [Fintype V] [DecidableEq V] in
theorem across_erase (hf : g.forest F) (hw : g.walk F a b) (hi : i ∈ g.path F a b)
    (hx : g.walk F x a) : g.walk (F.erase i) x a ∨ g.walk (F.erase i) x b := by
  obtain ⟨l,hl,h⟩ := g.forest_test hf (g.path_sub _ _ _ hi)
  have he := ne_zero_of_eq_one h
  have hd := (g.test_path hf hw hl he).mp hi
  have hx' : l x=l a ∨ l x=l b := by
    rcases bit_cases (l a) with ha|ha <;> rcases bit_cases (l b) with hb|hb <;>
      rcases bit_cases (l x) with h1|h1 <;> simp_all only [ne_eq,not_true_eq_false,
        true_or,or_true,not_false_eq_true,one_ne_zero,zero_ne_one]
  have hs := g.path_sub _ _ _ hi
  rcases hx' with h1|h1
  · exact .inl (by by_contra hn;exact (g.test_path hf hx hl he).mp (g.in_path.mpr ⟨hs,hn⟩) h1)
  exact .inr (by
    by_contra hn
    exact (g.test_path hf (g.walk_trans hx hw) hl he).mp (g.in_path.mpr ⟨hs,hn⟩) h1)

namespace Grove
variable {g} (s : g.Grove F X U)
include s

omit [Fintype V] [DecidableEq V] in
theorem forest : g.forest F := by
  intro i hi hw
  apply s.minimal _ hi
  intro x hx
  obtain ⟨u,hu,h⟩ := s.reach x hx
  exact ⟨u,hu,g.bypass hw h⟩

omit [Fintype V] [DecidableEq V] in
theorem vital (he : i ∈ F) :
    ∃ x ∈ X,¬g.connectedTo (F.erase i) U x := by
  by_contra! hn
  exact s.minimal _ he hn

theorem independent : g.independent F U := by
  intro a ha b hb hw
  by_contra hn
  obtain ⟨i,hi,_⟩ := g.last_tip s.forest hw hn
  obtain ⟨x,hx,h₀⟩ := s.vital (g.path_sub _ _ _ hi)
  obtain ⟨u,hu,h⟩ := s.reach x hx
  have hx' := g.in_path.mpr (And.intro (g.path_sub _ _ _ hi)
    (show ¬g.walk (F.erase i) x u from fun h' => h₀ ⟨u,hu,h'⟩))
  have hxa := g.walk_trans (g.walk_symm (g.path_origin h hx').2) (g.path_origin hw hi).2
  rcases g.across_erase s.forest hw hi hxa with h|h
  · exact h₀ ⟨a,ha,h⟩
  exact h₀ ⟨b,hb,h⟩

omit [Fintype V] in
theorem mark : ∃ A ⊆ U, A.card ≤ X.card ∧ g.routesTo F X A ∧ g.coversEdges F (X ∪ A) := by
  have hr : ∀ x,∃ y, x ∈ X → y ∈ U ∧ g.walk F x y := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨y,hy,hw⟩ := s.reach x hx
      exact ⟨y,fun _ => ⟨hy,hw⟩⟩
    exact ⟨x,fun h => (hx h).elim⟩
  choose r h using hr
  refine ⟨X.image r,?_,card_image_le,fun x hx => ⟨_,mem_image_of_mem _ hx,(h _ hx).2⟩,?_⟩
  · intro _ hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (h x hx).1
  intro i hi
  obtain ⟨x,hx,hn⟩ := s.vital hi
  have hx' := mem_image_of_mem r hx
  have hpath := g.in_path.mpr (And.intro hi
    (show ¬g.walk (F.erase i) x (r x) from fun he => hn ⟨_,(h _ hx).1,he⟩))
  exact ⟨(x,r x),(g.users_mem (mem_union_left _ hx) (mem_union_right _ hx') (h _ hx).2).mpr hpath⟩

end Grove

end
end R67.Net
