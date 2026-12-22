import RP.SF167.BandBase
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band


theorem Attach.upEdge (he : g.StepEdge N i v x) (h : Attach g N p A x S c b) :
    Attach g N p A v S (g.cost i+c) b := by
  obtain ⟨y,hy,R,hr,hd,t,ht,hc,hl⟩ := h
  exact ⟨y,hy,R,hr,hd,_,add_le_add le_rfl ht,rooted.via he hc,
    by unfold net at hl ⊢; linarith only [hl]⟩

theorem Attach.quiet (h : Attach g N p A x S c b) (hj : g.rooted N x T a)
    (hd : Disjoint S T) (hn : Disjoint T A) :
    Attach g N p A x (S ∪ T) (c+a) b := by
  obtain ⟨y,hy,R,hr,hR,t,ht,hc,hl⟩ := h
  refine ⟨y,inter_subset_inter subset_union_left (Subset.refl _) hy,R ∪ T,
    union_subset_union hr (Subset.refl _),disjoint_union_left.mpr ⟨hR,hn⟩,
    t+a,add_le_add ht le_rfl,?_,?_⟩
  · rw [← insert_union]
    exact hc.glue hj
  rw [net_sum hd,net_sum (hd.mono_left hr)]
  linarith only [hl]

/-- At a branching point with two contacts, continue on the lighter
claimed side. Either the discarded part is nonnegative, or the sum of
both requested prize lists is already bounded by the one-port allowance. -/
theorem Attach.busy (hp : ∀ v, 0 ≤ p v) (h : Attach g N p A x S c b)
    (hj : g.rooted N x T a) (hd : Disjoint S T) (hle : value p S ≤ value p T)
    (hm : peak p T ≤ b) :
    Hit g N p ∨ Attach g N p A x (S ∪ T) (c+a) b := by
  rcases process hj hp with hh|hn
  · exact Or.inl hh
  obtain ⟨y,hy,R,hr,hR,t,ht,hc,hl⟩ := h
  right
  refine ⟨y,inter_subset_inter subset_union_left (Subset.refl _) hy,R,
    hr.trans subset_union_left,hR,t,ht.trans (le_add_of_nonneg_right hj.price),hc,?_⟩
  by_cases h0 : 0 ≤ net p T a
  · rw [net_sum hd]
    linarith only [hl,h0]
  have hcap := net_cap hn hm
  unfold net at hcap h0 ⊢
  rw [value_sum hd]
  unfold Δ at hcap h0 ⊢
  unfold margin
  linarith only [ht,hj.price,hle,hcap,h0,value_nn hp S,value_nn hp T,value_nn hp R]

theorem Attach.swap (h : Attach g N p A x (T ∪ S) (a+c) b) :
    Attach g N p A x (S ∪ T) (c+a) b := by rwa [union_comm,add_comm]

theorem contact (hp : ∀ v, 0 ≤ p v) (hb : 0 ≤ b) (h : g.RootCode N x S c)
    (hh : ∀ v ∈ S, p v ≤ b) (hn : (S ∩ A).Nonempty) :
    Hit g N p ∨ Attach g N p A x S c b := by
  induction h with
  | @spot x S hs =>
    obtain ⟨y,hy⟩ := hn
    have hxy := mem_singleton.mp (hs (mem_inter.mp hy).1)
    subst y
    have he : S = {x} := Subset.antisymm hs (singleton_subset_iff.mpr (mem_inter.mp hy).1)
    right
    refine ⟨x,hy,∅,empty_subset _,disjoint_empty_left _,0,le_rfl,(rooted.empty _ _ _).head,?_⟩
    have hcap := hh _ (mem_inter.mp hy).1
    simp [he,net,value,margin,Δ]
    linarith only [hb,hcap]
  | lift he _ ih => exact (ih hh hn).imp_right (Attach.upEdge he)
  | @fork x S T c a h1 h2 hd ih ik =>
    have hs : ∀ v ∈ S, p v ≤ b := fun v h => hh _ (mem_union_left _ h)
    have ht : ∀ v ∈ T, p v ≤ b := fun v h => hh _ (mem_union_right _ h)
    by_cases hS : (S ∩ A).Nonempty
    · rcases ih hs hS with hg|q
      · exact .inl hg
      by_cases hT : (T ∩ A).Nonempty
      · rcases le_total (value p S) (value p T) with hle|hle
        · exact q.busy hp h2.real hd hle (peak_le hb ht)
        · rcases ik ht hT with hg|q'
          · exact .inl hg
          · exact (q'.busy hp h1.real hd.symm hle (peak_le hb hs)).imp_right Attach.swap
      · have h0 : Disjoint T A := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hT)
        exact .inr (q.quiet h2.real hd h0)
    · have hT : (T ∩ A).Nonempty := by
        obtain ⟨v,hv⟩ := hn
        obtain ⟨hv',ha⟩ := mem_inter.mp hv
        exact ⟨v,mem_inter.mpr ⟨(mem_union.mp hv').resolve_left
          (fun hx => hS ⟨v,mem_inter.mpr ⟨hx,ha⟩⟩),ha⟩⟩
      have h0 : Disjoint S A := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hS)
      exact (ik ht hT).imp_right (fun q => (q.quiet h1.real hd.symm h0).swap)

end Band
end
end R67.Net
