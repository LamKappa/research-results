import RP.SF165.Rate.Graph.Current

namespace R65.Rate.Graph.Ends
open Finset
noncomputable section
open scoped Classical
variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E] {G : Ends V E}
    {A : Finset E} {f : E → ℤ} {s u w : V} {S : Finset V} {e : E}

def delta (s u v : V) : ℤ := (if s=v then 1 else 0)-(if u=v then 1 else 0)

structure Reachable (G : Ends V E) (A : Finset E) (f : E → ℤ)
    (s : V) (S : Finset V) : Prop where
  start : s ∈ S
  reach : ∀ u ∈ S, ∃ g : E → ℤ, Fits A g ∧
    (∀ i ∈ A, (G.a i ∉ S ∨ G.b i ∉ S) → g i = f i) ∧
    ∀ v, G.divergence A g v = G.divergence A f v + delta s u v

theorem choose_step (hf : Fits A f) (he : e ∈ A ∩ G.cut S) (hn : G.outward f S e ≠ 1) :
    ∃ u ∈ S, ∃ v ∉ S, ∃ z : ℤ,
      -1 ≤ f e+z ∧ f e+z ≤ 1 ∧
      (G.a e=v ∨ G.b e=v) ∧ (G.a e=u ∨ G.b e=u) ∧
      ∀ x, (if G.a e=x then z else 0)-(if G.b e=x then z else 0) = delta u v x := by
  obtain ⟨ha,hb⟩ := mem_inter.mp he
  have hc := G.mem_cut.mp hb
  have h₁ := hf _ ha
  by_cases ax : G.a e ∈ S
  · have bx : G.b e ∉ S := fun h => hc (iff_of_true ax h)
    simp only [outward,ax,bx,ite_true,ite_false] at hn
    exact ⟨_,ax,_,bx,1,by omega,by omega,.inr rfl,.inl rfl,fun _ => rfl⟩
  have bx : G.b e ∈ S := by tauto
  simp only [outward,ax,bx,ite_true,ite_false] at hn
  refine ⟨_,bx,_,ax,-1,by omega,by omega,.inl rfl,.inr rfl,?_⟩
  intro x
  unfold delta
  split_ifs <;> omega

omit [Fintype E] in
theorem Reachable.extend (hr : G.Reachable A f s S) (hu : u ∈ S) (hw : w ∉ S)
    (he : e ∈ A) (z : ℤ) (hz : -1 ≤ f e+z) (hz' : f e+z ≤ 1)
    (hw' : G.a e=w ∨ G.b e=w) (hu' : G.a e=u ∨ G.b e=u)
    (hb : ∀ v, (if G.a e=v then z else 0)-(if G.b e=v then z else 0) = delta u w v) :
    G.Reachable A f s (insert w S) := by
  refine ⟨mem_insert_of_mem hr.start,?_⟩
  intro a ha
  rcases mem_insert.mp ha with heq|ha
  · subst a
    obtain ⟨g,hg,h₁,h₂⟩ := hr.reach _ hu
    have hn : G.a e ∉ S ∨ G.b e ∉ S := by rcases hw' with e|e <;> simp [e,hw]
    have hge := h₁ e he hn
    have hn' : G.a e ∈ insert w S ∧ G.b e ∈ insert w S := by
      have hne : u ≠ w := fun he => hw (he ▸ hu)
      rcases hw' with a|a <;> rcases hu' with b|b <;>
        first | exact (hne (b.symm.trans a)).elim | simp [a,b,hu]
    refine ⟨change g e z,?_,?_,?_⟩
    · intro i hi
      by_cases h : e=i
      · subst i; simpa [change,hge] using And.intro hz hz'
      simpa [change,h] using hg i hi
    · intro i hi hout
      have hne : e ≠ i := by intro hh;subst i;tauto
      have hsub := subset_insert w S
      have hn : G.a i ∉ S ∨ G.b i ∉ S :=
        hout.imp (fun h hx => h (hsub hx)) (fun h hx => h (hsub hx))
      simpa [change,hne] using h₁ i hi hn
    intro v
    rw [G.div_change he,h₂,hb]
    unfold delta
    ring
  obtain ⟨g,hg,h₁,h₂⟩ := hr.reach _ ha
  have hs := subset_insert w S
  exact ⟨g,hg,fun i hi h => h₁ _ hi
    (h.imp (fun hb hx => hb (hs hx)) (fun hb hx => hb (hs hx))),h₂⟩

end
end R65.Rate.Graph.Ends
