import RP.SF165.Stop.Request
import RP.SF165.Stop.Glue

/-! Insert each already marked point once, in descending credit order.
One actual subset of the trial tree serves the whole family of full and
discounted bills. Earlier contacts in different components are allowed. -/

namespace R65.Stop.NetCost
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v : V} {p q : V → ℚ} {a b t : ℚ}

variable {P G J : Finset E} {u z a₀ b₀ : V} {e : E}

variable {W : Finset V} {d : V → ℚ}

theorem on_cycle (h : Addition g F H S M W p d A R) (hx : x ∉ A)
    (hM : A ⊆ M) (hnew : x ∈ M) (hn : ∀ v ∈ A, d x ≤ d v)
    (hr : Request g F S M W p d) (hz : z ∈ A) (hw : g.walk H x z)
    (hpos : 0 < d x) (hreal : g.overlay.walk (link g H R A) x z) :
    ∃ B, Addition g F H S M W p d (insert x A) B := by
  obtain ⟨y,hy,hxy,hout⟩ := first_old hz hreal
  obtain ⟨T,ht⟩ := hr.channel x hnew y (hM hy) (fun he => hx (he.symm ▸ hy))
    hpos (hn _ hy) (g.lift_walk hxy h.sub)
  have ho := bypass ht.material h.sub hxy
  have hnext : g.overlay.walk (link g H (R \ T) (insert x A)) x y :=
    g.overlay.walk_trans (paid (mem_insert_self _ _) (mem_insert_of_mem hz) hw _)
      (g.overlay.walk_symm (g.overlay.lift_walk hout (link_mono g H ho (subset_insert _ _))))
  have hs : A ⊆ W ∪ senior M d x := fun _ hv =>
    mem_union_right _ (mem_filter.mpr ⟨hM hv,hn _ hv⟩)
  refine ⟨R \ T,sdiff_subset.trans h.sub,?_,?_⟩
  · intro u hu v hv huv
    exact switch hr.forest h.sub hs ht hxy hnext (mem_union_left _ hu) (mem_union_left _ hv)
      (h.paths u hu v hv huv)
  intro q hq
  rw [sum_insert hx]
  have hd := detached hr.forest h.sub hs ht hxy hnext hq.nonneg hq.cap
  have hm := mono hq.nonneg (subset_insert x A) g H
  linarith only [hd,h.rule _ hq,hm]

theorem Request.build (hr : Request g F S M W p d) (H : Finset E)
    (hA : A ⊆ M) : ∃ B, Addition g F H S M W p d A B := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h|h
    · subst A;exact ⟨_,start ..⟩
    obtain ⟨x,hx,hm⟩ := exists_min_image A d h
    have hM := (erase_subset x A).trans hA
    obtain ⟨R,hR⟩ := ih _ (erase_ssubset hx) hM
    have hh : ∀ y ∈ A.erase x, d x ≤ d y := fun _ hy => hm _ (erase_subset _ _ hy)
    have hn := notMem_erase x A
    suffices ∃ B, Addition g F H S M W p d (insert x (A.erase x)) B by
      rwa [insert_erase hx] at this
    rcases le_or_gt (d x) 0 with hd|hd
    · exact ⟨R,idle_contact hR hn hd⟩
    by_cases hq : ∀ y ∈ A.erase x, ¬g.walk H x y
    · exact ⟨R,first_contact hR hn (hA hx) hq⟩
    push Not at hq
    obtain ⟨y,hy,hxy⟩ := hq
    by_cases hlink : g.overlay.walk (link g H R (A.erase x)) x y
    · exact on_cycle hR hn hM (hA hx) hh hr hy hxy hd hlink
    exact ⟨R,repeat_contact hR hn hM (hA hx) hh hr hy hxy hlink⟩

structure Inserted (g : Net V E D) (F H : Finset E) (X S M W : Finset V)
    (p d : V → ℚ) (R : Finset E) : Prop where
  sub : R ⊆ F
  access : ∀ u ∈ W, ∀ v ∈ W, g.walk F u v → g.walk (H ∪ R) u v
  rule : ∀ q, Funds S M p d q →
    g.bill R + rent g (H ∪ R) (X ∪ S) q + (∑ v ∈ M, d v) ≤
      g.bill F + rent g F S q + rent g H X q

theorem Request.inserted (hr : Request g F S M W p d) (H : Finset E) (hx : M ⊆ X) :
    ∃ R, Inserted g F H X S M W p d R := by
  obtain ⟨R,hR⟩ := hr.build H (Subset.refl M)
  refine ⟨R,hR.sub,fun u hu v hv h => link_sound (hR.paths _ hu _ hv h),?_⟩
  intro q hq
  have hg := glue (k:=g.overlay) (W:=link g H R M) (Z:=H ∪ R)
    hq.nonneg hx hr.touched (fun _ _ hw => g.lift_walk hw subset_union_left)
    (fun _ _ _ _ => link_sound)
  linarith only [hg,hR.rule _ hq]

end
end R65.Stop.NetCost
