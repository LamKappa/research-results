import RP.SF167.Stabilize
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}

open R67.Split

def Marked (M : Finset E) (p : V → ℚ) : Prop :=
  ∀ i ∈ M, g.cost i ≤ p (g.ends i).1 ∧ g.cost i ≤ p (g.ends i).2

theorem mark_pair (hu : U ∈ g.parts F) (hf : g.Stable F p) (ha : a ∈ U)
    (hm : M ⊆ F) (hw : g.Marked M p)
    (hi : i ∈ live (g.partEdges F M U) g.cost) :
    ∃ x ∈ live U p, ∃ y ∈ live U p,
      UniquePair (g.face F a) (live (g.partEdges F F U) g.cost) i x y ∧
        g.cost i ≤ p x ∧ g.cost i ≤ p y := by
  obtain ⟨hi',hc⟩ := mem_filter.mp hi
  obtain ⟨h1,h2⟩ := g.owners hm hi'
  have hm' := g.owned_sub _ _ _ hi'
  obtain ⟨b1,b2⟩ := hw _ hm'
  have hx : (g.ends i).1 ∈ live U p := mem_filter.mpr ⟨h1,hc.trans_le b1⟩
  have hy : (g.ends i).2 ∈ live U p := mem_filter.mpr ⟨h2,hc.trans_le b2⟩
  have h0 := g.face_jump hf.forest (hm hm') (g.same_part hu h1 ha)
  have hne : ¬ ((g.ends i).1 ∈ g.face F a i ↔ (g.ends i).2 ∈ g.face F a i) :=
    fun he => h0 (sub_eq_zero.mpr (tagged.mpr he))
  have hs : Same (g.face F a) ((live (g.partEdges F F U) g.cost).erase i)
      (g.ends i).1 (g.ends i).2 := by
    intro j hj
    exact tagged.mp (g.face_closed F a j i (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hj).1,hm hm'⟩))
  by_cases h : (g.ends i).1 ∈ g.face F a i
  · exact ⟨_,hx,_,hy,⟨h,fun hy' => hne (iff_of_true h hy'),hs⟩,b1,b2⟩
  · have hy' : (g.ends i).2 ∈ g.face F a i := by
      by_contra h'
      exact hne (iff_of_false h h')
    exact ⟨_,hy,_,hx,⟨hy',h,hs.symm⟩,b2,b1⟩

theorem physical_split (hu : U ∈ g.parts F) (hf : g.Stable F p)
    (ha : a ∈ U) (hmax : p a = peak p U) (hm : M ⊆ F) (hw : g.Marked M p) :
    Sturdy (g.face F a) (live (g.partEdges F F U) g.cost) (live (g.partEdges F M U) g.cost)
      (live U p) p g.cost a := by
  refine ⟨(g.face_nested F a).sub ((live_sub _ _).trans (g.owned_sub _ _ _)),
    ?_,fun _ _ => g.not_face F a _,?_,fun _ h => (mem_filter.mp h).2,
    filter_subset_filter _ (g.owned_mono hm F U),fun _ => g.mark_pair hu hf ha hm hw,?_⟩
  · rcases (hf.nn a).eq_or_lt with he|hp
    · exact Or.inr he.symm
    · exact Or.inl (mem_filter.mpr ⟨ha,hp⟩)
  · intro x hx
    exact ⟨(mem_filter.mp hx).2,(le_peak p (mem_filter.mp hx).1).trans_eq hmax.symm⟩
  · intro R hr
    obtain ⟨B,hb,ha',hcost⟩ := g.deletion_bound hu (hr.trans (live_sub _ _)) hf ha
    refine ⟨B ∩ live U p, inter_subset_right,ha'.sub inter_subset_left,?_⟩
    rw [hmax,← sum_live (fun v hv => dead_zero (fun x _ => hf.nn x) (hb hv))]
    exact hcost

omit [Fintype V] [DecidableEq E] in
theorem return_all {s : E → Finset V} {X : Finset V}
    (h : Prices s F M (live U p) p w a X d) (hp : ∀ v, 0 ≤ p v)
    (hn : S.Nonempty) :
    ∃ R ⊆ F, ∀ B ⊆ U, Untouched s R S B →
      (∑ x ∈ S, d x) - peak d S + (∑ x ∈ B, p x) ≤ ∑ i ∈ R, w i := by
  rw [sum_live (S:=S) (fun v _ => h.absent v)]
  by_cases hx : (S ∩ X).Nonempty
  · obtain ⟨u,hu,R,hr,_,hb⟩ := h.rebate _ inter_subset_right hx
    refine ⟨R,hr,?_⟩
    intro B hb' ht
    rw [sum_live (A:=live U p) (fun v hv => dead_zero (fun v _ => hp v) (hb' hv))]
    have h1 := hb (B ∩ live U p) inter_subset_right ⟨ht.1.sub inter_subset_left,
      fun _ h1 _ h2 => ht.2 _ (mem_inter.mp h1).1 _ (mem_inter.mp h2).1⟩
    linarith only [h1,le_peak d (mem_inter.mp hu).1]
  · obtain ⟨v,hv⟩ := hn
    refine ⟨∅,empty_subset _,?_⟩
    intro B _ ht
    have he : B=∅ := eq_empty_of_forall_notMem fun _ h => ht.2 _ h _ hv (by simp [Same])
    rw [he,not_nonempty_iff_eq_empty.mp hx]
    simp [peak_nn]

end
end R67.Net
