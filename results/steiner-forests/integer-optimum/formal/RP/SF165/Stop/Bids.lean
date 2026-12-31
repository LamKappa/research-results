import RP.SF165.Stop.Project

/-! A rooted table can issue either a genuine unrooted improvement or a
rooted bid meeting an external ceiling. The same endpoint tags are used to
extract the item and the amount. -/

namespace R65.Stop.Leaf
noncomputable section
open Finset R67 R67.Net R67.Net.Band
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F : Finset E} {S B U : Finset V} {x y : V}
    {p q : V → ℚ} {M : Finset (E ⊕ V)} {Z : Finset (V ⊕ V)}

def opening (g : Net V E D) (N : Finset E) (S : Finset V) (p q : V → ℚ)
    (F : Finset E) (B : Finset V) : Prop :=
  F ⊆ N ∧ B ⊆ S ∧ g.joins F B ∧ g.bill F + peak p B < ∑ v ∈ B, q v

def accepted (g : Net V E D) (N : Finset E) (S : Finset V) (q : V → ℚ)
    (x : V) (fee : ℚ) (F : Finset E) (B : Finset V) : Prop :=
  F ⊆ N ∧ B ⊆ S ∧ (∀ v ∈ B, g.walk F x v) ∧ g.bill F + fee < ∑ v ∈ B, q v

theorem opening_of_gain (hq : ∀ v ∈ S, q v ≤ p v)
    (h : (graph g p q).Gain (attach N univ) (pay p S) M Z) :
    opening g N S p q M.toLeft Z.toRight := by
  obtain ⟨hm,hj,hh,hc⟩ := h
  obtain ⟨hs,he,_⟩ := to_leaves hh
  have ht : Z.toRight ⊆ M.toRight := by
    intro v hv
    have hvr := mem_toRight.mp hv
    by_contra hn
    have he' : Z = {Sum.inr v} := by
      ext a
      rw [mem_singleton]
      exact ⟨fun ha => by_contra fun hne => hn (pendant (hj _ ha _ hvr) hne),
        fun heq => heq.symm ▸ hvr⟩
    rw [show (∑ v ∈ Z, pay p S v) = pay p S (.inr v) by rw [he',sum_singleton]] at hc
    exact hc.not_ge ((le_peak _ hvr).trans (le_add_of_nonneg_left (bill_nn _ _)))
  refine ⟨body hm,hs,fun _ ha _ hb =>
    project (hj _ (mem_toRight.mp ha) _ (mem_toRight.mp hb)),?_⟩
  have hl := bill_inside (g:=g) (fun _ hv => hq _ (hs hv)) ht
  change (graph g p q).bill M + peak (pay p S) Z < Band.value (pay p S) Z at hc
  rw [he,pay_total hs,pay_peak hs] at hc
  linarith only [hl,hc]

theorem accepted_of_file {a fee : ℚ} {L : Finset (V ⊕ V)}
    (hq : ∀ v ∈ S, q v ≤ p v)
    (hs : ∀ v ∈ L, 0 < pay p S v)
    (h : Desk.Valid (graph g p q) (attach N univ) (pay p S) L
      (.inl x) {Sum.inl x} a ⟨M,Z⟩)
    (hc : a < -fee) :
    accepted g N S q x fee M.toLeft Z.toRight := by
  have hpos : ∀ v ∈ Z, 0 < pay p S v := fun _ hv => hs _ (h.small hv)
  obtain ⟨hu,he,h0⟩ := to_leaves hpos
  have hw (v : V) (hv : v ∈ Z.toRight) :
      (graph g p q).walk M (.inl x) (.inr v) :=
    h.links _ (mem_union_right _ (mem_toRight.mp hv))
  refine ⟨body h.sub,hu,fun _ hv => project (hw _ hv),?_⟩
  have ht : Z.toRight ⊆ M.toRight :=
    fun _ hv => pendant (hw _ hv) (by simp)
  have hl := bill_inside (g:=g) (fun _ hv => hq _ (hu hv)) ht
  have hb : (graph g p q).bill M - (1-Δ)*Band.value (pay p S) Z ≤ a := h.cost
  rw [he,pay_total hu] at hb
  have hn := sum_nonneg (s:=Z.toRight) (f:=p) (fun _ hv => (h0 _ hv).le)
  unfold Δ at hb
  linarith only [hb,hl,hn,hc]

end
end R65.Stop.Leaf
