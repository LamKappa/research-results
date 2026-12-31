import RP.SF165.Supply.Forest
import RP.SF167.RouteList

/-! An ordered forest on the actual available multigraph. One unique
earlier crossing never substitutes for an internal path. -/
namespace R65.Supply.Activation
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Net (tag)
open scoped Classical

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E]
    {g : Net V E D} {F K T A B : Finset E} {w : E → ℕ}
    {e e₁ e₂ : E} {x y z : V} {U W X S : Finset V} {l : V → Bit}

def upto (K : Finset E) (w : E → ℕ) (e : E) := K.filter fun f => w f≤w e

structure Ordered (g : Net V E D) (A : Finset E) (w : E → ℕ) (K : Finset E) : Prop where
  sub : K ⊆ A
  forest : g.forest K
  same : ∀ e ∈ A,g.walk (upto K w e) (g.ends e).1 (g.ends e).2

theorem ordered (g : Net V E D) (A : Finset E) (w : E → ℕ) :
    ∃ K,Ordered g A w K := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|hn
    · exact ⟨∅,Subset.refl _,by simp [R67.Net.forest],by simp⟩
    obtain ⟨e,he,hm⟩ := exists_max_image A w hn
    obtain ⟨K,hk⟩ := ih _ (erase_ssubset he)
    have hs : K ⊆ A := hk.sub.trans (erase_subset ..)
    by_cases h : g.walk K (g.ends e).1 (g.ends e).2
    · refine ⟨K,hs,hk.forest,?_⟩
      intro i hi
      by_cases hv : i=e
      · subst i
        exact g.lift_walk h (fun j hj => mem_filter.mpr ⟨hj,hm _ (hs hj)⟩)
      exact hk.same i (mem_erase.mpr ⟨hv,hi⟩)
    refine ⟨insert e K,insert_subset he hs,ForestDP.forest_insert hk.forest h,?_⟩
    intro i hi
    by_cases hv : i=e
    · subst i
      exact g.walk_edge (mem_filter.mpr ⟨mem_insert_self ..,le_rfl⟩)
    exact g.lift_walk (hk.same i (mem_erase.mpr ⟨hv,hi⟩))
      (filter_subset_filter _ (subset_insert ..))

section
omit [Fintype V] [DecidableEq V]

theorem Ordered.links (h : Ordered g A w K) (he : e ∈ A) :
    g.walk K (g.ends e).1 (g.ends e).2 :=
  g.lift_walk (h.same _ he) (filter_subset ..)

theorem Ordered.reaches (h : Ordered g A w K) (hw : g.walk A x y) :
    g.walk K x y := ForestDP.walk_transfer (fun _ he => h.links he) hw

theorem Ordered.first (h : Ordered g A w K) (he : e ∈ A)
    (hj : g.jump l e≠0) (h₀ : ∀ f ∈ A,w f≤w e → g.jump l f≠0 → f=e) :
    e ∈ K := by
  by_contra hn
  apply hj
  apply sub_eq_zero.mpr
  apply g.walk_const (h.same _ he)
  intro f hf
  obtain ⟨hf,hq⟩ := mem_filter.mp hf
  by_contra hx
  exact hn (h₀ f (h.sub hf) hq (sub_ne_zero.mpr hx) ▸ hf)

omit [DecidableEq E] in
theorem jump_add (g : Net V E D) (l m : V → Bit) (e : E) :
    g.jump (l+m) e=g.jump l e+g.jump m e := by
  simp only [R67.Net.jump,Pi.add_apply]; abel

theorem jump_unique (hw : g.walk F x y) (hl : l x=l y)
    (he : g.jump l e≠0) (h₀ : ∀ f ∈ F,g.jump l f ≠ 0 → f=e) :
    g.walk (F.erase e) x y := by
  apply g.walk_iff_cut.mpr
  intro m hm
  by_cases hx : g.jump m e=0
  · apply g.walk_const hw
    intro f hf
    by_cases ha : f=e
    · exact ha.symm ▸ sub_eq_zero.mp hx
    exact hm _ (mem_erase.mpr ⟨ha,hf⟩)
  have hv : g.closed F (l+m) := by
    intro f hf
    apply sub_eq_zero.mp
    rw [←show g.jump (l+m) f=(l+m) (g.ends f).1-(l+m) (g.ends f).2 from rfl,
      jump_add]
    by_cases ha : f=e
    · subst f
      rw [(bit_cases _).resolve_left he,(bit_cases _).resolve_left hx]
      decide
    rw [not_not.mp (mt (h₀ _ hf) ha),
      show g.jump m f=0 from sub_eq_zero.mpr (hm _ (mem_erase.mpr ⟨ha,hf⟩)),zero_add]
  have h := g.walk_const hw hv
  rw [Pi.add_apply,Pi.add_apply,hl] at h
  exact add_left_cancel h

theorem Ordered.inside (h : Ordered g A w K)
    (hi : e₁ ∈ A) (hl : l (g.ends e₁).1=l (g.ends e₁).2) (he : g.jump l e≠0)
    (h₀ : ∀ f ∈ A,w f ≤ w e₁ → g.jump l f ≠ 0 → f=e) :
    g.walk (K.erase e) (g.ends e₁).1 (g.ends e₁).2 := by
  have hs := h.same _ hi
  have hw := jump_unique hs hl he (fun f hf =>
    h₀ _ (h.sub (mem_filter.mp hf).1) (mem_filter.mp hf).2)
  exact g.lift_walk hw (fun _ hh => mem_erase.mpr
    ⟨(mem_erase.mp hh).1,(mem_filter.mp (mem_erase.mp hh).2).1⟩)

end
end
end R65.Supply.Activation
