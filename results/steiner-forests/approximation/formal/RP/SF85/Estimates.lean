import RP.SF85.GraphTasks
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}
variable {W W' : Finset (V × V)}
variable {L K : Finset (V × V)} {q : V × V → ℚ} {c : ℚ} {n : ℕ}

variable [Fintype E] {g} {n' : ℕ} {c' : ℚ} {O : Finset (Parcel.Posted V)}


omit [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem billed_image {ι κ : Type} [DecidableEq κ] {q : κ → ℚ}
    (hq : ∀ e, 0 ≤ q e) (f : ι → κ) (S : Finset ι) :
    ∑ x ∈ S.image f, q x ≤ ∑ i ∈ S, q (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [image_insert,sum_insert hi]
    by_cases hh : f i ∈ S.image f
    · rw [insert_eq_of_mem hh]; exact ih.trans (le_add_of_nonneg_left (hq _))
    rw [sum_insert hh]
    exact add_le_add le_rfl ih

omit [Fintype V] in
theorem estimate.join (h1 : g.estimate q K n c) (h2 : g.estimate q L n' c')
    (hq : ∀ e, 0 ≤ q e) : g.estimate q (K∪L) (n+n') (c+c') := by
  refine ⟨fun e he => (mem_union.mp he).elim (h1.1 _) (h2.1 _),
    (card_union_le _ _).trans (Nat.add_le_add h1.2.1 h2.2.1),?_⟩
  have h3 : (∑ e ∈ K ∪ L, q e)+(∑ e ∈ K ∩ L, q e) = (∑ e ∈ K, q e)+(∑ e ∈ L, q e) := sum_union_inter
  have h4 : 0 ≤ ∑ e ∈ K ∩ L, q e := sum_nonneg (fun _ _ => hq _)
  linarith only [h3,h4,h1.2.2,h2.2.2]

omit [Fintype V] in
theorem Job.relax {B₀ : Finset D} (h : g.Job q A₀ n c) (hs : B₀ ⊆ A₀)
    (hn : n ≤ n') (hc : c ≤ c') : g.Job q B₀ n' c' := by
  obtain ⟨K,⟨h1,h2,h3⟩,hh⟩ := h
  exact ⟨K,⟨h1,h2.trans hn,h3.trans hc⟩,fun d hd => hh d (hs hd)⟩

omit [Fintype V] in
theorem Job.join [DecidableEq D] {B₀ : Finset D} (h : g.Job q A₀ n c) (h' : g.Job q B₀ n' c')
    (hq : ∀ e, 0 ≤ q e) : g.Job q (A₀ ∪ B₀) (n+n') (c+c') := by
  obtain ⟨K,h1,hh⟩ := h
  obtain ⟨L,h2,ht⟩ := h'
  refine ⟨_,h1.join h2 hq,?_⟩
  intro d hd
  rcases mem_union.mp hd with ha|ha
  · exact g.jobGraph.lift_walk (hh _ ha) subset_union_left
  exact g.jobGraph.lift_walk (ht _ ha) subset_union_right

omit [Fintype V] in
theorem jobs_sum [DecidableEq D] {ι : Type} {s : Finset ι} {v : ι → ℚ} {a : ι → Finset D}
    (h : ∀ i ∈ s, g.Job q (a i) n (v i))
    (hq : ∀ e, 0 ≤ q e) :
    g.Job q (s.biUnion a) (s.card*n) (∑ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [biUnion_empty,sum_empty]
    exact ⟨∅,by simp [estimate,Parcel.Supplied],by simp [licensed,onNames]⟩
  | @insert i s hi ih =>
    rw [biUnion_insert,sum_insert hi,card_insert_of_notMem hi,add_comm s.card,Nat.add_mul,one_mul]
    exact (h i (mem_insert_self _ _)).join (ih (fun _ h' => h _ (mem_insert_of_mem h'))) hq

omit [Fintype V] in
theorem GroupJob.fuse (h1 : g.GroupJob q Q B n c) (h2 : g.GroupJob q M A n' c')
    (hq : ∀ e, 0 ≤ q e) (hr : ∀ l, g.agrees Q B l → g.agrees M A l →
      ∀ d ∈ A₀, l (g.ask d).1=l (g.ask d).2) : g.Job q A₀ (n+n') (c+c') := by
  obtain ⟨K,hK,h⟩ := h1
  obtain ⟨L,hL,h'⟩ := h2
  refine ⟨_,hK.join hL hq,g.license ?_⟩
  intro l hl
  obtain ⟨h3,h4⟩ := g.jobGraph.closed_union.mp hl
  exact hr _ (h l h3) (h' l h4)


end
end R85.Net

