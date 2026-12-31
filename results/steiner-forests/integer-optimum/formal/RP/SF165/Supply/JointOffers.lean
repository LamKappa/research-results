import RP.SF165.Supply.Trial
import RP.SF165.Supply.Setup
import RP.SF165.Supply.Recall

/-! A public rejection supplies a simultaneous bound for every family of
disjoint rows. The activation scale, the forced set and the cuts are chosen
once before the hidden packet is refreshed. -/
namespace R65.Supply.Sale
noncomputable section
open Finset
open R67 hiding Net Menu Width Pouch center packSize prec prec_pos
open R65.Supply.Net (observed same_packet)
open R65.Supply.Net.Source
open R65.Supply.Net.RootBand
open R67.Net (SideScale)
open Bucket
open scoped Classical

variable {V E D I J : Type} [DecidableEq I] [DecidableEq D]
    [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    {g : Net V E D} {A : Finset D} {H : Finset E}
    {a : I → Menu D} {y u v : I → ℚ} {S K : Finset I} {z : I → Option D} {i : I}
    {C : Dial} {k n b : ℕ} {c : ℚ} {r : Setup}
    {O : Finset J} {roots : J → Finset D} {rows : J → Finset I} {cost : J → ℚ → Prop}

def Quote (g : Net V E D) (a : I → Menu D) (y u : I → ℚ) (C : Dial)
    (k n : ℕ) (A : Finset D) (S : Finset I) (cost : ℚ → Prop) :=
  ∃ K ⊆ S,K.card ≤ k ∧ ∃ z, (∀ i ∈ K,z i ∈ (a i).choices) ∧
    ∀ L,S \ K ⊆ L → ∀ pr : V × V → ℚ, g.Folded a y u L pr C.lamp (frac C) →
      ∃ c,cost c ∧ g.Job pr (principal A a K z) n (c + ∑ i ∈ K,actual a u z i)

def Underwrites (g : Net V E D) (a : I → Menu D) (y u : I → ℚ) (r : Setup)
    (A : Finset D) (S : Finset I) (cost : ℚ → Prop) :=
  ∃ (State : Type) (T : ℚ) (v : I → ℚ)
    (F : Family g A S y v r.C.lamp.M T State),
    (∀ s,Selection a u (F.packet s) v) ∧
    ∀ s,∀ I ⊆ S,F.consistent s I → cost (F.receipt s I)

theorem quote [Nonempty V] {B : ℚ → Prop}
    (ha : A.card ≤ r.n) (he : Underwrites g a y u r A S B) :
    Quote g a y u r.C r.cap r.jobs A S B := by
  obtain ⟨State,T,v,F,valid,hcost⟩ := he
  let a₀ := F.sheet F.first
  let w := r.ok.cut
  rcases a₀.T_pos.eq_or_lt with hT|hT
  · refine ⟨∅,empty_subset _,Nat.zero_le _,fun _ => none,by simp,?_⟩
    intro L _ pr hp
    obtain ⟨s,hs,_,_⟩ := F.refresh F.first ∅ (empty_subset _)
    refine ⟨_,hcost s ∅ (empty_subset _) hs,?_⟩
    simp [principal,Pouch.collected]
    have h1 := (F.sheet s).on ∅ (empty_subset _)
    simp [Pouch.collected] at h1
    have h2 := ((F.sheet s).cost ∅ (empty_subset _)).trans_eq hT.symm
    have h3 := free_tree h1 (le_antisymm h2 (g.bill_nn _)) (ha.trans w.task) hp.basic
    have h4 := F.earns s ∅ (empty_subset _) ∅
    simp only [inter_empty,g.bill_empty,mul_zero,sum_empty,sub_zero,←hT,add_zero,observed,
      sum_const_zero] at h4
    exact h3.relax (Subset.refl _) le_rfl h4
  obtain ⟨K,H,t,h⟩ := large_group hT w.steps w.limits.age a₀.positive a₀.sum
  choose z hz using (valid F.first)
  have h₁ : F.packet F.first=packet a z :=
    funext fun i => (hz i).2.1
  have h₂ : actual a u z=v := funext fun i => (hz i).2.2.symm
  refine ⟨K,h.bound,h.large,z,fun i _ => (hz i).1,?_⟩
  intro L hL pr hp
  have hsL : H ⊆ L := fun _ hi => hL (mem_sdiff.mpr ⟨h.sub hi,disjoint_right.mp h.separated hi⟩)
  have hΩ : 0 < (r.Ω:ℚ) := by exact_mod_cast (show 0 < r.Ω from w.steps)
  obtain ⟨Z,hZ,hmiss,b₀,levels,β,φ,hs,trees,hpeak,hpub⟩ :=
    hp.slices _ hsL _ (div_pos h.start hΩ) h.rest
  obtain ⟨ha',hX⟩ := root_size ha h (a₀.sum_arms h.bound) g (F.packet F.first)
  have hz' := hZ.trans h.sub
  have hbudget := w.budget h.start hX hT.le
  have hfree := h.trim a₀.positive
    (hmiss.trans (mul_le_mul_of_nonneg_left (a₀.sum_le h.sub) prec_pos.le))
  obtain ⟨s,I,hi,hgood,F₀,q,hg,hq⟩ := F.offer w.limits hs hz' h.bound
    (h.separated.mono_right hZ) (mul_pos w.reach (div_pos h.start hΩ)) hbudget hfree
  have ht := (trees _ _ (valid s)).restrict hi
  have hc := ht.final_job r.ok ha' hpeak hX (a₀.sum_le (hi.trans hz')) hpub hg
  refine ⟨_,hcost _ _ (union_subset h.bound (hi.trans hz')) hgood,?_⟩
  rw [principal,←h₁,h₂]
  exact hc.relax (Subset.refl _) le_rfl hq

omit [Fintype V] in
theorem merged {p : V × V → ℚ} {K : J → Finset I} {v : J → ℚ}
    {m : J → I → Option D}
    (hd : (O : Set J).PairwiseDisjoint K) (hq : ∀ e,0 ≤ p e)
    (ht : ∀ j ∈ O,g.Job p (principal (roots j) a (K j) (m j)) n
      (v j + ∑ i ∈ K j,actual a u (m j) i))
    (he : ∀ j ∈ O,∀ i ∈ K j,z i=m j i) :
    g.Job p (principal (O.biUnion roots) a (O.biUnion K) z) (O.card*n)
      ((∑ j ∈ O,v j) + ∑ i ∈ O.biUnion K,actual a u z i) := by
  have h₁ := R67.Net.jobs_sum ht hq
  rw [sum_biUnion hd,←sum_add_distrib]
  refine h₁.relax ?_ le_rfl (le_of_eq (sum_congr rfl ?_))
  · intro d hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨j,hj,h⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨j,hj,mem_union_left _ h⟩
    obtain ⟨i,hi,r,rfl⟩ := Pouch.enters.mp hx
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hi
    refine mem_biUnion.mpr ⟨j,hj,mem_union_right _ (Pouch.enters.mpr ⟨i,h,r,?_⟩)⟩
    rw [packet,packet,he _ hj _ h]
  intro j hj
  rw [actual_eq a u (he _ hj)]

theorem Certified.combine
    (hc : Certified g a y u C (b*k) (b*n) S (O.biUnion roots) c)
    (hn : O.card ≤ b) (hd : (O : Set J).PairwiseDisjoint rows)
    (hs : ∀ j ∈ O,rows j ⊆ S)
    (ht : ∀ j ∈ O,Quote g a y u C k n (roots j) (rows j) (cost j)) :
    ∃ v : J → ℚ,(∀ j ∈ O,cost j (v j)) ∧ c ≤ ∑ j ∈ O,v j := by
  unfold Quote at ht
  choose! K hk hsmall m hm hkeep using ht
  let D₀ := O.biUnion K
  have h₁ : D₀ ⊆ S := biUnion_subset.mpr fun j hj => (hk j hj).trans (hs j hj)
  have h₂ : D₀.card ≤ b*k :=
    (card_biUnion_le_card_mul _ _ _ hsmall).trans (Nat.mul_le_mul_right _ hn)
  have hdis : (O : Set J).PairwiseDisjoint K := fun i hi j hj ne =>
    (hd hi hj ne).mono (hk i hi) (hk j hj)
  have hz : ∀ i ∈ D₀,∃ t ∈ (a i).choices,∀ j ∈ O,i ∈ K j → t=m j i := by
    intro i hi
    obtain ⟨j,hj,h₃⟩ := mem_biUnion.mp hi
    refine ⟨m j i,hm _ hj _ h₃,?_⟩
    intro k hk hu
    by_cases h : j=k
    · rw [h]
    exact (disjoint_left.mp (hdis hj hk h) h₃ hu).elim
  choose! z hz' hz₀ using hz
  obtain ⟨p,hp,hl,hcheck⟩ := hc D₀ h₁ h₂ z hz'
  have h₃ (j) (hj : j ∈ O) : rows j \ K j ⊆ S \ D₀ := by
    intro i hi
    obtain ⟨hi,hnot⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨hs j hj hi,?_⟩
    intro h
    obtain ⟨k,hk',h'⟩ := mem_biUnion.mp h
    by_cases he : j=k
    · exact hnot (he.symm ▸ h')
    exact disjoint_left.mp (hd hj hk' he) hi (hk k hk' h')
  choose! v hv ht' using fun j hj => hkeep j hj _ (h₃ j hj) p hl
  have h := merged hdis hp ht' (z:=z) (fun j hj i hi => hz₀ i
    (mem_biUnion.mpr ⟨j,hj,hi⟩) j hj hi)
  exact ⟨v,hv,le_of_add_le_add_right (hcheck _ (h.relax
    (Subset.refl _) (Nat.mul_le_mul_right _ hn) le_rfl))⟩

theorem Certified.family [Nonempty V]
    (hc : Certified g a y u r.C (r.b*r.cap) (r.b*r.jobs) S (O.biUnion roots) c)
    (hn : O.card ≤ r.b) (hd : (O : Set J).PairwiseDisjoint rows)
    (hs : ∀ j ∈ O,rows j ⊆ S)
    (hA : ∀ j ∈ O,(roots j).card ≤ r.n)
    (ht : ∀ j ∈ O,Underwrites g a y u r (roots j) (rows j) (cost j)) :
    ∃ v : J → ℚ,(∀ j ∈ O,cost j (v j)) ∧ c ≤ ∑ j ∈ O,v j :=
  hc.combine hn hd hs fun j hj => quote (hA j hj) (ht j hj)

end
end R65.Supply.Sale
