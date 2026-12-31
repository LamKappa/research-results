import RP.SF165.Rate.Graph.WallTriple

/-! Terminal classification with a single, fixed port choice. The
hypothesis on requested directions is used only on a lone free wall. -/
namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {X E M : Type} [AddCommGroup M] [Module Bit M]
  [DecidableEq X] [DecidableEq E] [Fintype E] {G : Ends X E} {v : E → M}
  {h i j k : E} {W : Submodule Bit M} {Ask : M → Prop} {p : Selection G h}

theorem Code.two_walls (c : Code G v) (hw : v h ∈ W) (hk : k ≠ h)
    (hi : Free v h W i) (hj : Free v h W j) (he : v i+v j+v k=v h) :
    FreeBridge v h W k := by
  obtain ⟨u,hu,he'⟩ := hj.switch hw
  have hs : v k=v i+v u := by
    have eq : v i+v k=v u := add_left_cancel (by
      rw [← add_assoc,add_comm (v j),he,he'])
    rw [←eq,add_self_cancel]
  have hv : v k ∈ whole v h := hs.symm ▸ (whole v h).add_mem hi.1.in_whole hu.1.in_whole
  have hn : ¬ Buddy v h k := by
    intro hb
    obtain ⟨f,_,h₀,_⟩ := c.toggle h
    have h₁ := h₀ k hb
    rw [hs,map_add,h₀ _ hi.1,h₀ _ hu.1,bits_add] at h₁
    exact zero_ne_one h₁
  exact ⟨mem_filter.mpr ⟨mem_univ _,fun h' => (mem_rim.mp h').elim hk hn,hv⟩,
    i,u,hi,hu,hs⟩

def Triple (G : Ends X E) (v : E → M) (h : E) (W : Submodule Bit M)
    (p : Selection G h) (i j k : E) :=
  (Strong G h i ∧ Strong G h j ∧ Strong G h k) ∨
  (Free v h W i ∧ Joint G v h W p j ∧ Joint G v h W p k) ∨
  (Joint G v h W p i ∧ Free v h W j ∧ Joint G v h W p k) ∨
  (Joint G v h W p i ∧ Joint G v h W p j ∧ Free v h W k) ∨
  (FreeBridge v h W i ∧ Free v h W j ∧ Free v h W k) ∨
  (Free v h W i ∧ FreeBridge v h W j ∧ Free v h W k) ∨
  (Free v h W i ∧ Free v h W j ∧ FreeBridge v h W k)

omit [DecidableEq E] [Fintype E] in
theorem nonroot (hw : v h ∈ W) (hi : v i ∉ W) : i ≠ h :=
  fun he => hi (he.symm ▸ hw)

omit [Module Bit M] in
theorem offwall (hn : i ≠ h) (hb : ¬Buddy v h i) : i ∉ rim v h :=
  fun hi => (mem_rim.mp hi).elim hn hb

theorem Code.triple (c : Code G v) (hw : v h ∈ W) (ho : Orders G v h W Ask p)
    (hi : v i ∉ W) (hj : v j ∉ W) (hk : v k ∉ W)
    (he : v i+v j+v k=v h)
    (ha : Buddy v h i → Ask (v i)) (hb : Buddy v h j → Ask (v j))
    (hd : Buddy v h k → Ask (v k)) :
    Triple G v h W p i j k := by
  have h₁ := nonroot hw hi
  have h₂ := nonroot hw hj
  have h₃ := nonroot hw hk
  have he' : v j+v k+v i=v h := by rw [add_comm,←add_assoc,he]
  have he'' : v i+v k+v j=v h := by rw [add_right_comm,he]
  unfold Triple
  by_cases hA : Buddy v h i
  · have hF : Free v h W i := ⟨hA,hi⟩
    by_cases hB : Buddy v h j
    · have hG : Free v h W j := ⟨hB,hj⟩
      exact Or.inr (.inr (.inr (.inr (.inr (.inr ⟨hF,hG,c.two_walls hw h₃ hF hG he⟩)))))
    by_cases hC : Buddy v h k
    · have hG : Free v h W k := ⟨hC,hk⟩
      exact Or.inr (.inr (.inr (.inr (.inr (.inl ⟨hF,c.two_walls hw h₂ hF hG he'',hG⟩)))))
    exact Or.inr (.inl ⟨hF,c.single_wall hw ho (offwall h₂ hB) (offwall h₃ hC)
      hA he' (.inr (ha hA))⟩)
  by_cases hB : Buddy v h j
  · have hF : Free v h W j := ⟨hB,hj⟩
    by_cases hC : Buddy v h k
    · have hG : Free v h W k := ⟨hC,hk⟩
      exact Or.inr (.inr (.inr (.inr (.inl ⟨c.two_walls hw h₁ hF hG he',hF,hG⟩))))
    obtain ⟨hx,hy⟩ := c.single_wall hw ho (offwall h₁ hA) (offwall h₃ hC)
      hB he'' (.inr (hb hB))
    exact Or.inr (.inr (.inl ⟨hx,hF,hy⟩))
  by_cases hC : Buddy v h k
  · obtain ⟨hx,hy⟩ := c.single_wall hw ho (offwall h₁ hA) (offwall h₂ hB)
      hC he (.inr (hd hC))
    exact Or.inr (.inr (.inr (.inl ⟨hx,hy,hC,hk⟩)))
  exact Or.inl (c.bare_triple h₁ h₂ h₃ he hA hB hC)

end
end R65.Rate.Graph
