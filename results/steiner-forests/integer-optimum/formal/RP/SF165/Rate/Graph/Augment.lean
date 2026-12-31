import RP.SF165.Rate.Graph.Reach

/-! Integral unit-capacity cut feasibility. A minimum-deficiency flow is
augmented along a reachable prefix, preserving every edge not yet internal
to that prefix. Vertices may have simultaneous supply and demand. -/
namespace R65.Rate.Graph.Ends
open Finset
noncomputable section
open scoped Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
    {G : Ends V E} {A : Finset E} {w : V → ℤ} {f : E → ℤ}

theorem maximal_reach (G : Ends V E) (hf : Fits A f) (s : V) :
    ∃ S : Finset V, G.Reachable A f s S ∧ ∀ e ∈ A ∩ G.cut S,G.outward f S e = 1 := by
  let set := (univ : Finset V).powerset.filter (G.Reachable A f s)
  have hs : G.Reachable A f s {s} := by
    refine ⟨mem_singleton_self _,?_⟩
    intro u hu
    obtain rfl := mem_singleton.mp hu
    exact ⟨f,hf,fun _ _ _ => rfl,fun _ => by simp [delta]⟩
  obtain ⟨S,hh,hm⟩ := set.exists_max_image Finset.card
    ⟨{s},mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hs⟩⟩
  have hr := (mem_filter.mp hh).2
  refine ⟨S,hr,?_⟩
  intro e he
  by_contra hn
  obtain ⟨u,hu,w,hw,z,hz,hz',hw',hu',hb⟩ := choose_step hf he hn
  have he' := hr.extend hu hw (mem_inter.mp he).1 z hz hz' hw' hu' hb
  have h := hm (insert w S) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),he'⟩)
  rw [card_insert_of_notMem hw] at h
  omega

def shortage (G : Ends V E) (A : Finset E) (w : V → ℤ) (f : E → ℤ) :=
  ∑ u, (w u - G.divergence A f u).toNat

omit [DecidableEq E] [Fintype E] in
theorem lowest (G : Ends V E) (A : Finset E) (w : V → ℤ) :
    ∃ f, Fits A f ∧ ∀ g,Fits A g → G.shortage A w f ≤ G.shortage A w g := by
  have h : ∃ n : ℕ, ∃ f,Fits A f ∧ G.shortage A w f=n :=
    ⟨_,0,fun _ _ => by simp,rfl⟩
  obtain ⟨f,hf,he⟩ := Nat.find_spec h
  exact ⟨f,hf,fun g hg => he.le.trans (Nat.find_min' h ⟨g,hg,rfl⟩)⟩

omit [DecidableEq E] [Fintype E] in
theorem lower_failure {s u : V} {g : E → ℤ} (hs : G.divergence A f s < w s)
    (hu : w u < G.divergence A f u)
    (ht : ∀ v, G.divergence A g v = G.divergence A f v + delta s u v) :
    G.shortage A w g < G.shortage A w f := by
  have hn : u ≠ s := by intro h;subst u;omega
  apply sum_lt_sum
  · intro i _
    rw [ht,delta]
    by_cases eq : u=i
    · subst i
      simp only [ite_eq_right (Ne.symm hn)]
      omega
    simp only [ite_eq_right eq]
    split <;> omega
  refine ⟨s,mem_univ _,?_⟩
  rw [ht,delta,ite_eq_left rfl,ite_eq_right hn]
  omega

theorem integral_flow (G : Ends V E) (A : Finset E) (w : V → ℤ)
    (hw : ∑ u,w u = 0)
    (hc : ∀ S, ∑ u ∈ S,w u ≤ ((A ∩ G.cut S).card:ℤ)) :
    ∃ f, Fits A f ∧ ∀ v,G.divergence A f v = w v := by
  obtain ⟨f,hf,hmin⟩ := G.lowest A w
  have h₁ (s : V) : w s ≤ G.divergence A f s := by
    by_contra! hs
    obtain ⟨S,hr,ht⟩ := G.maximal_reach hf s
    have hn (u) (hu : u ∈ S) : G.divergence A f u ≤ w u := by
      by_contra! h
      obtain ⟨g,hg,_,he⟩ := hr.reach u hu
      exact (hmin g hg).not_gt (lower_failure hs h he)
    have hh := sum_lt_sum hn ⟨s,hr.start,hs⟩
    have hsum := sum_congr (rfl : A ∩ G.cut S = _) ht
    rw [G.div_cut,hsum,sum_const,nsmul_eq_mul,mul_one] at hh
    exact (hc S).not_gt hh
  refine ⟨f,hf,?_⟩
  intro u
  by_contra hn
  have hh := sum_lt_sum (s:=univ) (fun i _ => h₁ i) ⟨u,mem_univ _,(h₁ u).lt_of_ne (Ne.symm hn)⟩
  rw [hw,G.div_zero] at hh
  exact (lt_irrefl _ hh)

end
end R65.Rate.Graph.Ends
