import RP.SF165.Stop.Projection
import RP.SF165.Stop.Request
import RP.SF165.Stop.Channel

/-! Turn a local channel into a genuine rebate on the entire forest
with its virtual links. Outside high points project to raised local
points. A low detached branch is paid at most its local raised peak. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

namespace Layer

variable (h : Field g N F K p rank a t o w m)
include h

open Cut.Scan

omit h in
theorem branch_bound (hu : U ∈ g.parts F) (hx : touches g F K U x)
    (hb : b ≤ peak p U) (hl : analysis g F K p a U (peg g F K U x) < b) :
    p x ≤ analysis g F K p a U (peg g F K U x) := by
  let r := peg g F K U x
  have h0 : p x ≤ peak p (g.block (external g F K U) r) :=
    le_peak _ (g.in_block.mpr (access hu hx).2)
  have ht : port g F K p U r < b := (le_max_left _ _).trans_lt hl
  have hd : peak p (g.block (external g F K U) r) ≤ peak p U := by
    by_contra! hh
    exact ht.not_ge (hb.trans (le_min le_rfl hh.le))
  exact (le_min (h0.trans hd) h0).trans (le_max_left _ _)

theorem refund (hu : U ∈ g.parts F) (hx : touches g F K U x) (hy : touches g F K U y)
    (hb : b ≤ peak p U)
    (hc : PathCut (sheet g F K p a w m U).side (g.partEdges F F U) U
      (analysis g F K p a U) w (peg g F K U x) (peg g F K U y) b T)
    (ha : g.independent ((F ∪ K) \ T) B)
    (hconn : ∀ v ∈ B, g.walk (F ∪ K) x v)
    (hn : ∀ v ∈ B, ¬g.walk ((F ∪ K) \ T) x v)
    (hr : ∀ v ∈ B, ¬g.walk ((F ∪ K) \ T) y v) :
    b + (∑ v ∈ B, p v) ≤ ∑ e ∈ T, w e := by
  let f := peg g F K U
  have ht (v) (hv : v ∈ B) : touches g F K U v := by
    obtain ⟨u,hu',hxu⟩ := hx
    exact ⟨u,hu',g.walk_trans (g.walk_symm (hconn v hv)) hxu⟩
  have hs : B.image f ⊆ U := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact (access hu (ht _ hv)).1
  have he (v) (hv : v ∈ B) (u) (hu' : u ∈ B)
      (hh : Same (sheet g F K p a w m U).side T (f v) (f u)) :
      v = u := ha _ hv _ hu' ((projected_same h hu (ht _ hv) (ht _ hu') hc.sub).mpr hh)
  have hi : Set.InjOn f B :=
    fun _ hv _ hu' eq => he _ hv _ hu' (by rw [eq]; exact Same.refl _ _ _)
  have he' : Apart (sheet g F K p a w m U).side T (B.image f) := by
    intro v hv u hu' hh
    obtain ⟨v',hv',rfl⟩ := mem_image.mp hv
    obtain ⟨u',hu'',rfl⟩ := mem_image.mp hu'
    exact congrArg f (he _ hv' _ hu'' hh)
  have hne (y) (hy : touches g F K U y) (hny : ∀ v ∈ B, ¬g.walk ((F ∪ K) \ T) y v) :
      ∀ u ∈ B.image f, ¬Same (sheet g F K p a w m U).side T u (f y) := by
    intro u hu' heq
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu'
    exact hny v hv ((projected_same h hu hy (ht _ hv) hc.sub).mpr heq.symm)
  have hs₁ := hne x hx hn
  have hs₂ := hne y hy hr
  refine le_trans ?_ (hc.pays _ hs he' hs₁ hs₂)
  rw [sum_image hi]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro v hv
  have hf := mem_image_of_mem f hv
  apply branch_bound hu (ht v hv) hb
  exact lt_of_not_ge fun hd => (hc.covers _ (hs hf) hd).elim (hs₁ _ hf) (hs₂ _ hf)

theorem lifted_channel (hu : U ∈ g.parts F) (hx : touches g F K U x) (hy : touches g F K U y)
    (hb : b ≤ peak p U) (ha : ∀ v ∈ A, b ≤ p v)
    (hc : PathCut (sheet g F K p a w m U).side (g.partEdges F F U) U
      (analysis g F K p a U) w (peg g F K U x) (peg g F K U y) b T) :
    NetCost.Channel (Body.changed g w) (F ∪ K) S A p x y b T := by
  refine ⟨?_,?_,?_⟩
  · intro e he
    have hm := (g.owned_sub ..) (hc.sub he)
    apply g.in_path.mpr
    refine ⟨mem_union_left _ hm,?_⟩
    intro hw
    have hh := projected_same h hu hx hy (singleton_subset_iff.mpr (hc.sub he))
    rw [sdiff_singleton_eq_erase] at hh
    exact hc.splits _ he (hh.mp hw _ (mem_singleton_self _))
  · intro v hv hw
    have ht : touches g F K U v := by
      obtain ⟨u,hu',hx'⟩ := hx
      exact ⟨u,hu',g.walk_trans (g.walk_symm hw) hx'⟩
    have hh := hc.covers _ (access hu ht).1 (projection_charge ht hu (ha _ hv) hb a)
    exact hh.imp (fun h' => (projected_same h hu hx ht hc.sub).mpr h'.symm)
      (fun h' => (projected_same h hu hy ht hc.sub).mpr h'.symm)
  intro B _ hi hd h₁ h₂
  rw [Body.changed_bill g (fun _ he => (h.discount (g.owned_sub _ _ _ (hc.sub he))).1)]
  exact refund h hu hx hy hb hc hi hd h₁ h₂

end Layer

end
end R65.Stop
