import RP.SF167.Graft
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T K P B S G H : Finset E} {U W X A L : Finset V} {x y z a b u v : V}
    {e i j : E} {p : V → ℚ} {w : E → ℚ} {l : V → Bit} {d c t : ℚ}

variable {Q N : Finset E} {B₀ U₀ : Finset V} {v₀ v₁ : V} {M₀ fee₀ : ℚ}
  {W₁ W₂ : Finset (V × V)} {d₀ : D} {A₀ : Finset D}

omit [Fintype V] [DecidableEq V] in
theorem cover_more (hc : g.coversEdges F X) (hs : X ⊆ U) : g.coversEdges F U := by
  intro e he
  obtain ⟨x,hx,y,hy,hw,h⟩ := g.user_exists hc he
  exact ⟨(x,y),(g.users_mem (hs hx) (hs hy) hw).mpr h⟩

omit [Fintype V] in
theorem cover_sum (hf : g.forest (F ∪ G)) (hc : g.coversEdges F X)
    (hg : g.coversEdges G U) : g.coversEdges (F ∪ G) (X ∪ U) := by
  have use (Q : Finset E) (B₀ : Finset V) (hs : Q ⊆ F ∪ G)
      (hb : B₀ ⊆ X ∪ U) (h : g.coversEdges Q B₀) (i : E) (hi : i ∈ Q) :
      (g.usersOf (F ∪ G) (X ∪ U) i).Nonempty := by
    obtain ⟨x,hx,y,hy,hw,he⟩ := g.user_exists h hi
    rw [g.sub_path_eq hf hw hs] at he
    exact ⟨(x,y),(g.users_mem (hb hx) (hb hy) (g.lift_walk hw hs)).mpr he⟩
  intro i hi
  exact (mem_union.mp hi).elim (use _ _ subset_union_left subset_union_left hc i)
    (use _ _ subset_union_right subset_union_right hg i)

variable {g} {R D₀ : ℚ}

omit [Fintype V] [DecidableEq V] in
theorem RunIn.less (r : g.RunIn F X K a b) (hf : g.forest F)
    (hs : G ⊆ F) (hx : U ⊆ X) (hc : g.coversEdges G U)
    (hi : i ∈ K) (h : i ∈ G) : g.RunIn G U K a b := by
  obtain ⟨u,hu,v,hv,hw,he⟩ := g.user_exists hc h
  have he' := g.sub_path_eq hf hw hs
  have h₁ := g.lift_walk hw hs
  have ht : K ⊆ G := by
    intro j hj
    apply g.path_sub G u v
    rw [he']
    exact r.same _ (hx hu) _ (hx hv) h₁ _ hi _ hj (he'.subset he)
  have hw' : g.walk G a b := g.lift_walk (g.path_walk hf r.walk) (r.path.symm.subset.trans ht)
  refine ⟨hw',r.path.trans (g.sub_path_eq hf hw' hs).symm,?_⟩
  intro x hx' y hy h
  rw [g.sub_path_eq hf h hs]
  exact r.same _ (hx hx') _ (hx hy) (g.lift_walk h hs)

omit [Fintype V] [DecidableEq V] in
theorem RunIn.narrow (r : g.RunIn F U K a b) (hs : X ⊆ U) :
    g.RunIn F X K a b :=
  ⟨r.walk,r.path,fun _ h₁ _ h₂ => r.same _ (hs h₁) _ (hs h₂)⟩

omit [Fintype V] in
theorem Guard.more (h : g.Guard F X D₀ R) (hs : X ⊆ U) : g.Guard F U D₀ R :=
  ⟨h.forest,g.cover_more h.seen hs,fun _ _ _ r => h.short _ _ _ (r.narrow hs),
   fun _ _ _ r _ _ _ r' => h.apart _ _ _ (r.narrow hs) _ _ _ (r'.narrow hs)⟩

omit [Fintype V] in
theorem Guard.append (h : g.Guard F X D₀ R) (h' : g.Guard G A D₀ R)
    (hu : g.vertices F ⊆ U) (hi : g.independent G U) (hs : g.Faces G A U D₀) :
    g.Guard (F ∪ G) (X ∪ A) D₀ R := by
  have hf := g.graft h.forest h'.forest hu hi
  have hd {K : Finset E} {x a b : V} (r : g.RunIn (F ∪ G) (X ∪ A) K a b)
      (hx : x ∈ g.vertices K) : g.RunIn F X K a b ∨ g.RunIn G A K a b := by
    obtain ⟨i,hi,_⟩ := g.mem_vertices.mp hx
    exact (mem_union.mp (r.sub hi)).imp
      (r.less hf subset_union_left subset_union_left h.seen hi)
      (r.less hf subset_union_right subset_union_right h'.seen hi)
  refine ⟨hf,g.cover_sum hf h.seen h'.seen,?_,?_⟩
  · intro K a b r x hx y hy t ht
    exact (hd r hx).elim (fun w => h.short _ _ _ w _ hx _ hy _ ht)
      (fun w => h'.short _ _ _ w _ hx _ hy _ ht)
  intro K a b r C u v r' hdis x hx y hy t ht he
  rcases hd r hx with w|w <;> rcases hd r' hy with z|z
  · exact h.apart _ _ _ w _ _ _ z hdis _ hx _ hy _ ht he
  · exact .inr (hs _ _ _ z _ hy _ (hu (g.vertices_mono w.sub hx)) _ he.symm)
  · exact .inl (hs _ _ _ w _ hx _ (hu (g.vertices_mono z.sub hy)) _ he)
  exact h'.apart _ _ _ w _ _ _ z hdis _ hx _ hy _ ht he

end
end R67.Net
