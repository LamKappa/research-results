import RP.SF167.BandContact
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band


variable [Fintype V]

/-- The only contact requested in advance is y. The actual one chosen
may be a shared claimed vertex. The returned old winner list is unchanged. -/
theorem side_read (hp : ∀ v, 0 ≤ p v) (hb : 0 ≤ b)
    (hl : ∀ v ∈ L, p v ≤ b) (hy : y ∈ A)
    (h : g.rooted N v (insert y L) c) :
    Hit g N p ∨ ∃ z ∈ A, ∃ R ⊆ L, Disjoint R A ∧ ∃ a,
      g.rooted N z (insert v R) a ∧ net p R a ≤ net p L c + margin b := by
  obtain ⟨s,hs,hr⟩ := h.code
  have hm (x) (_hx : x ∈ insert y L) : masked p L x ≤ b := by
    unfold masked
    split
    · exact hl _ ‹_›
    · exact hb
  have h0 : (insert y L ∩ A).Nonempty := ⟨y,mem_inter.mpr ⟨mem_insert_self _ _,hy⟩⟩
  rcases contact (mask_pos hp L) hb hr hm h0 with hit|ha
  · exact Or.inl (unmask hit)
  obtain ⟨z,hz,R,_,hd,t,_,hw,hb'⟩ := ha
  have hw' := hw.head.move (y:=z) (mem_insert_of_mem (mem_insert_self _ _))
  refine .inr ⟨z,(mem_inter.mp hz).2,R ∩ L,inter_subset_right,hd.mono_left inter_subset_left,
    t,hw'.sub ?_,?_⟩
  · exact insert_subset_insert _ (inter_subset_left.trans (subset_insert _ _))
  unfold net at hb' ⊢
  rw [mask_keep _ (subset_insert _ _),mask_bill] at hb'
  linarith only [hb',hs]

/-- The pins X and the claimed vertices are two separate sets. -/
def Packed (g : Net V E D) (N : Finset E) (p : V → ℚ) (L : Finset V)
    (x : V) (X : Finset V) (z : ℚ) :=
  ∃ S ⊆ L, ∃ c, g.rooted N x (X ∪ S) c ∧ net p S c ≤ z

omit [Fintype V] in
theorem Packed.sub (h : Packed g N p L x X a) (hs : U ⊆ X) : Packed g N p L x U a := by
  obtain ⟨S,hS,c,hc,he⟩ := h
  exact ⟨S,hS,c,hc.sub (union_subset_union hs (Subset.refl _)),he⟩

omit [Fintype V] in
theorem Packed.bump (h : Packed g N p L x X a) (hc : a ≤ b) : Packed g N p L x X b := by
  obtain ⟨S,hS,c,hw,he⟩ := h
  exact ⟨S,hS,c,hw,he.trans hc⟩

omit [Fintype V] in
theorem Packed.grow (h : Packed g N p L x X a) (hl : L ⊆ H) : Packed g N p H x X a := by
  obtain ⟨S,hS,c,hw,he⟩ := h
  exact ⟨S,hS.trans hl,c,hw,he⟩

omit [Fintype V] in
theorem Packed.self (g : Net V E D) (N : Finset E) (p : V → ℚ) (L : Finset V) (x : V) :
    Packed g N p L x {x} 0 := by
  refine ⟨∅,empty_subset _,0,?_,by simp [net,value]⟩
  simpa using (rooted.empty g N x).head

omit [Fintype V] in
theorem Packed.move (h : Packed g N p L x X a) (hy : y ∈ X) :
    Packed g N p L y X a := by
  obtain ⟨S,hS,c,hw,he⟩ := h
  exact ⟨S,hS,c,hw.move (mem_union_left _ hy),he⟩

omit [Fintype V] in
theorem Packed.inspect (hp : ∀ v, 0 ≤ p v) (h : Packed g N p L x X c) :
    Hit g N p ∨ -peak p L ≤ c := by
  obtain ⟨S,hS,b,hw,he⟩ := h
  rcases process (hw.sub (subset_union_right (s₁:=X))) hp with hit|b'
  · exact Or.inl hit
  have hm : peak p S ≤ peak p L := peak_le (peak_nn _ _) (fun _ hs => le_peak p (hS hs))
  have h' := net_cap b' hm
  right
  unfold Δ at h'
  unfold net Δ at he h'
  linarith only [h',he,value_nn hp S]

theorem Packed.extend (hp : ∀ v, 0 ≤ p v) (hb : 0 ≤ b) (hl : ∀ v ∈ L, p v ≤ b)
    (h : Packed g N p L x X a) (hy : y ∈ X) (k : Packed g N p L y {y,v} c) :
    Hit g N p ∨ Packed g N p L x (insert v X) (a+(c+margin b)) := by
  obtain ⟨S,hS,s,hw,he⟩ := h
  obtain ⟨T,hT,t,hw',he'⟩ := k
  have hm := (hw'.move (y:=v) (by simp)).sub
    (show insert y T ⊆ ({y,v} ∪ T) by intro u hu; simp at hu ⊢; tauto)
  rcases side_read hp hb (fun v hv => hl v (hT hv)) (mem_union_left S hy) hm with hit|ha
  · exact Or.inl hit
  obtain ⟨z,hz,R,hR,hd,u,h1,h2⟩ := ha
  have hh : Disjoint S R := (hd.mono_right subset_union_right).symm
  refine Or.inr ⟨S ∪ R,union_subset hS (hR.trans hT),s+u,(hw.fuse h1 hz).sub ?_,?_⟩
  · intro v hv
    simp at hv ⊢
    tauto
  · rw [net_sum hh]
    linarith only [he,he',h2]

omit [Fintype V] in
theorem Packed.award (h : Packed g N p L x X a) (hd : Disjoint L H) (hh : H ⊆ X) :
    Packed g N p (L ∪ H) x X (a - (1-Δ)*value p H) := by
  obtain ⟨S,hS,c,hw,he⟩ := h
  refine ⟨S ∪ H,union_subset_union hS (Subset.refl _),c,hw.sub ?_,?_⟩
  · exact union_subset subset_union_left
      (union_subset subset_union_right (hh.trans subset_union_left))
  · unfold net at he ⊢
    rw [value_sum (hd.mono_left hS)]
    linarith only [he]

end Band
end
end R67.Net
