import RP.SF167.AccessBill
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}
variable {W W' : Finset (V × V)}

variable {ι : Type} {N K L : Finset ι} {b t : ι} {r : ι → V} {y₀ m : ι → ℚ} {z c c' d' : ℚ}
variable {s : ι → V} {radius : ι → ℚ} {α : ℚ}


omit [Fintype V] [DecidableEq V] in
theorem bill_family (K : Finset ι) (p : ι → Finset E) :
    g.bill (K.biUnion p) ≤ ∑ b ∈ K, g.bill (p b) := by
  induction K using Finset.induction_on with
  | empty => simp
  | @insert b K hb ih =>
    rw [biUnion_insert,sum_insert hb]
    exact (g.union_le _ _).trans (add_le_add le_rfl ih)

def accessFactor (_ : Unit := ()) : ℚ := 2/prec
def stretch (_ : Unit := ()) : ℚ := 1+2*accessFactor
theorem access_pos : 0 < accessFactor := by exact div_pos (by norm_num) prec_pos
theorem stretch_pos : 0 < stretch := by have := access_pos; unfold stretch;positivity

theorem shortcuts (hw : ∀ b ∈ N, g.connectedTo H U (r b))
    (hc : ∀ b ∈ N, ∃ v ∈ U, g.within (r b) v (radius b)) :
    ∃ M, g.bill M ≤ prec*g.bill H ∧
      ∀ b ∈ N, g.nearRoot (H ∪ M) U (r b) (stretch*radius b) := by
  have hn (b) (hb : b ∈ N) : 0 ≤ radius b := by
    obtain ⟨_,_,h⟩ := hc b hb
    exact h.nn
  let s := fun b => accessFactor * radius b
  obtain ⟨K,hk⟩ := g.separate_greedy H U r s N (fun _ hb => mul_nonneg access_pos.le (hn _ hb))
  have hex (b) (hb : b ∈ K) :
      ∃ T, g.bill T ≤ radius b ∧ (∃ v ∈ U, g.walk T (r b) v) := by
    obtain ⟨v,hv,T,hw,h⟩ := hc b (hk.sub hb)
    exact ⟨T,h,_,hv,hw⟩
  choose! F hf hh using hex
  let M := K.biUnion F
  refine ⟨M,?_,?_⟩
  · have hp := hk.bound hw
    unfold s at hp
    rw [← mul_sum] at hp
    have hs := (g.bill_family K F).trans (sum_le_sum hf)
    unfold accessFactor at hp
    have hprec := prec_pos
    field_simp at hp
    linarith only [hp,hs]
  intro b hb
  rcases hk.close b hb with ⟨v,hv,h⟩|⟨t,ht,hm,h⟩
  · refine ⟨v,hv,(h.more subset_union_left).mono ?_⟩
    unfold s stretch
    linarith only [hn _ hb,mul_nonneg access_pos.le (hn _ hb)]
  · obtain ⟨v,hv,ht'⟩ := hh _ ht
    have h1 : g.shortIn (H ∪ M) (r t) v (radius t) :=
      ⟨_,(subset_biUnion_of_mem F ht).trans subset_union_right,ht',hf _ ht⟩
    refine ⟨v,hv,((h.more subset_union_left).trans h1).mono ?_⟩
    have ht'' : radius t ≤ radius b := le_of_mul_le_mul_left hm access_pos
    unfold s at hm
    unfold s stretch
    linarith only [hm,ht'']

omit [Fintype V] [DecidableEq V] in
theorem stop_first (hw : g.walk F x y) (hy : y ∈ U)
    (hv : ∀ i ∈ Q, (g.ends i).1 ∈ U ∧ (g.ends i).2 ∈ U) :
    g.connectedTo (F \ Q) U x := by
  by_contra! hn
  unfold connectedTo at hn
  push Not at hn
  let l := fun v => if g.walk (F \ Q) x v then (1:Bit) else 0
  have hc : g.closed F l := by
    intro i hi
    by_cases h : i ∈ Q
    · obtain ⟨h1,h2⟩ := hv _ h
      simp [l,hn _ h1,hn _ h2]
    have he := g.walk_edge (mem_sdiff.mpr ⟨hi,h⟩)
    have h1 : g.walk (F \ Q) x (g.ends i).1 ↔ g.walk (F \ Q) x (g.ends i).2 :=
      ⟨fun h' => g.walk_trans h' he,fun h' => g.walk_trans h' (g.walk_symm he)⟩
    simp only [l,h1]
  have he := g.walk_const hw hc
  simp [l,g.walk_self,hn _ hy] at he

end
end R67.Net
