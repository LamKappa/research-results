import RP.SF85.FirstCell
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}
variable {g} [Fintype E] {q q' : V → V → ℚ} {st : g.Posts F X}
    {ι : Type} [DecidableEq ι] {Z Z₁ Z₂ : Finset ι} {f : ι → Pouch D} {r : ι → V}
    {vₜ : ι × Arm → V} {i₀ j₀ : ι} {z₀ : ι × Arm} {y₀ b₀ u₀ tax : ι → ℚ}
    {b₁ t₀ D₀ R₀ h₁ h₂ δ₀ : ℚ} {r₀ k n m N₀ : ℕ}
    {pkg : Patch V E}
open Parcel

namespace Stops
variable (s : g.Stops f Z U X q t c) (st : g.Posts F X)

theorem fill_from (hf : g.forest F) (hq : Ruler g q) (hw : g.walk F a b) (hb : b ∈ X)
    (h : s.InOrder a b Z₁ Z₂ F k b₁) (I : Finset ι)
    (hi : I ⊆ Z₁) (hx : x ∈ X) (hx' : g.between F a x b)
    (hmin : ∀ z ∈ s.yards I, priorTo g F a x z) (u tax : ι → ℚ) :
    PathBill g f Z₂ q u tax b₁ k x b I
      (st.tollOf q (g.path F x b)+s.allowance I+discount u tax I) := by
  induction I using Finset.strongInductionOn generalizing x with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl|hn
    · have hx₀ := g.walk_trans (g.walk_symm (g.between_walk hx')) hw
      have hu : s.allowance ∅=0 := by simp [allowance,yards,tips]
      refine (PathBill.plain (g.lift_walk hx₀ (subset_univ _))).raise ?_
      simpa [hu,discount] using st.along_price hf hq hx hb hx₀
    obtain ⟨A,hA,hmain,hk,hr,horder⟩ := h.first I hi hn
    have ha := s.yards_sub (hA.trans hi)
    obtain ⟨v,hv,w,hw',hvw,hv',hs⟩ :=
      s.sites_max hf hw (fun _ he => h.nodes _ (ha he)) hmain
    have hv₀ := h.nodes _ (ha hv)
    have hw₀ := h.nodes _ (ha hw')
    have hsub := (hA.trans hi).trans h.here
    have hm := s.yards_marked hsub
    have p₁ := s.unit_price st hf hq (hm hv) (hm hw') hv' hsub ((hA.trans hi).trans h.labels)
      hmain hk hs (hr _ hv _ hw') u tax
    have p₂ := ih _ (sdiff_ssubset hA hmain) (sdiff_subset.trans hi)
      (hm hw') hw₀ (fun _ he => (horder _ hw' _ he).2)
    have hd : Disjoint A (I \ A) := disjoint_sdiff_self_right
    have hd' : Disjoint (s.yards A) (s.yards (I \ A)) :=
      disjoint_left.mpr fun _ h₁ h₂ => (horder _ h₁ _ h₂).1 rfl
    have ht := s.add_pay hd'
    have hxv := hmin _ (s.yards_sub hA hv)
    have hprice := split_price (q:=q) st hf hw hx' hv₀ hxv
    have hprice' := split_price (q:=q) st hf hw hv₀ hw₀ hvw
    have hzero := g.walk_trans (g.walk_symm (g.between_walk hx')) (g.between_walk hv₀)
    have p₀ := st.along_price hf hq hx (hm hv) hzero
    have hr₀ := PathBill.join (.plain (g.lift_walk hzero (subset_univ _)))
      (p₁.join p₂ hd) (disjoint_empty_left _)
    have hc : A ∪ (I \ A)=I := union_sdiff_of_subset hA
    have hdisc : discount u tax I=discount u tax A+discount u tax (I \ A) :=
      (congrArg (discount u tax) hc.symm).trans (sum_union hd)
    rw [empty_union,hc] at hr₀
    rw [hc] at ht
    exact hr₀.raise (by linarith only [hprice,hprice',p₀,ht,hdisc])

theorem fill (hf : g.forest F) (hq : Ruler g q) (hw : g.walk F a b)
    (ha : a ∈ X) (hb : b ∈ X)
    (h : s.InOrder a b Z₁ Z₂ F k b₁) (u tax : ι → ℚ) :
    PathBill g f Z₂ q u tax b₁ k a b Z₁
      (st.tollOf q (g.path F a b)+s.allowance Z₁+discount u tax Z₁) := by
  exact s.fill_from st hf hq hw hb h _ (Subset.refl _) ha (g.between_start ..)
    (fun _ _ => by rw [priorTo,g.path_loop];exact empty_subset _) u tax

end Stops

end
end R85.Net

