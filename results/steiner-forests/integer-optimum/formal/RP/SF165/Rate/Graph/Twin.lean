import RP.SF165.Rate.Graph.Triple

/-! Two-person side with only one true single representative. The other
side contributes two real edge projections, which need not themselves
be public rows. Here and below a root pair is returned explicitly, for
the full-word identification and receipt test upstream. -/
namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {X E M : Type} [AddCommGroup M] [Module Bit M]
  [DecidableEq X] [DecidableEq E] [Fintype E] {G : Ends X E} {v : E → M}
  {h i j k : E} {W : Submodule Bit M} {Ask : M → Prop} {p : Selection G h}

def RootPair (v : E → M) (h i : E) (a b : M) :=
  (a=v h ∧ b=v i) ∨ (a=v i ∧ b=v h)

def FreeAt (v : E → M) (h : E) (W : Submodule Bit M) (x : M) :=
  ∃ i,v i=x ∧ Free v h W i

def PaidAt (v : E → M) (h : E) (W : Submodule Bit M) (x : M) :=
  ∃ i,v i=x ∧ Buddy v h i ∧ v i ∈ W

def Double (G : Ends X E) (v : E → M) (h : E) (W : Submodule Bit M)
    (p : Selection G h) (i : E) (a b : M) :=
  RootPair v h i a b ∨ Strong G h i ∨
  (Joint G v h W p i ∧ (PaidAt v h W a ∨ PaidAt v h W b)) ∨
  FreeAt v h W a ∨ FreeAt v h W b

def BridgeDouble (v : E → M) (h : E) (W : Submodule Bit M)
    (i : E) (a b : M) :=
  RootPair v h i a b ∨ (FreeAt v h W a ∧ PaidAt v h W b) ∨
    (PaidAt v h W a ∧ FreeAt v h W b) ∨
    (FreeBridge v h W i ∧ FreeAt v h W a ∧ FreeAt v h W b)

theorem Code.double_class (c : Code G v) (hw : v h ∈ W) (ho : Orders G v h W Ask p)
    (hi : v i ∉ whole v h) (hj : j ≠ h) (hk : k ≠ h)
    (he : v j+v k+v i=v h) :
    Double G v h W p i (v j) (v k) := by
  have h₀ := nonroot (h_mem v h) hi
  have h₁ : i ∉ rim v h := fun hi' => hi (row_mem v hi')
  have h₂ : ¬Buddy v h i := fun hx => hi hx.in_whole
  by_cases hA : Buddy v h j
  · by_cases hB : Buddy v h k
    · have hh := (whole v h).add_mem hA.in_whole hB.in_whole
      have hu := (whole v h).add_mem hh (h_mem v h)
      rw [←he,add_self_cancel] at hu
      contradiction
    by_cases hW : v j ∈ W
    · have hs : v k+v i+v j=v h := by rw [add_comm,← add_assoc,he]
      have hx := c.single_wall hw ho (offwall hk hB) h₁ hA hs (.inl hW)
      exact .inr (.inr (.inl ⟨hx.2,.inl ⟨j,rfl,hA,hW⟩⟩))
    exact .inr (.inr (.inr (.inl ⟨j,rfl,hA,hW⟩)))
  by_cases hB : Buddy v h k
  · by_cases hW : v k ∈ W
    · have hs : v j+v i+v k=v h := by rw [add_right_comm,he]
      have hx := c.single_wall hw ho (offwall hj hA) h₁ hB hs (.inl hW)
      exact .inr (.inr (.inl ⟨hx.2,.inr ⟨k,rfl,hB,hW⟩⟩))
    exact .inr (.inr (.inr (.inr ⟨k,rfl,hB,hW⟩)))
  exact .inr (.inl (c.bare_triple hj hk h₀ he hA hB h₂).2.2)

theorem Code.bridge_walls (c : Code G v) (hi : i ∈ spine v h)
    (hj : j ≠ h) (hk : k ≠ h) (he : v j+v k+v i=v h) :
    Buddy v h j ∧ Buddy v h k := by
  obtain ⟨hn,hv⟩ := (mem_filter.mp hi).2
  have h₀ := not_or.mp (mt mem_rim.mpr hn)
  have aux {a b : E} (ha : Buddy v h a) (hb : ¬Buddy v h b) (hb' : b ≠ h)
      (hs : v a+v b+v i=v h) : False := by
    obtain ⟨u,hu⟩ := ha
    have hm : v b + v i=v u := add_left_cancel (by rw [← add_assoc,hs,hu])
    exact (c.wall_pair (offwall hb' hb) hn ⟨a,(add_comm ..).trans hu⟩ hm).2.1 hv
  by_cases hA : Buddy v h j
  · exact ⟨hA,Classical.byContradiction fun hn => aux hA hn hk he⟩
  by_cases hB : Buddy v h k
  · exact (aux hB hA hj ((congrArg (· + v i) (add_comm ..)).trans he)).elim
  exact ((c.bare_triple hj hk h₀.1 he hA hB h₀.2).2.2.outside c hv).elim

theorem Code.bridge_class (c : Code G v) (hw : v h ∈ W)
    (hi : i ∈ spine v h) (hn : v i ∉ W)
    (hj : j ≠ h) (hk : k ≠ h) (he : v j+v k+v i=v h) :
    BridgeDouble v h W i (v j) (v k) := by
  obtain ⟨hA,hB⟩ := c.bridge_walls hi hj hk he
  by_cases ha : v j ∈ W
  · have hb : v k ∉ W := by
      intro hx
      have ht := W.add_mem (W.add_mem ha hx) hw
      rw [←he,add_self_cancel] at ht
      contradiction
    exact .inr (.inr (.inl ⟨⟨j,rfl,hA,ha⟩,k,rfl,hB,hb⟩))
  by_cases hb : v k ∈ W
  · exact .inr (.inl ⟨⟨j,rfl,hA,ha⟩,k,rfl,hB,hb⟩)
  exact .inr (.inr (.inr ⟨c.two_walls hw (nonroot hw hn) ⟨hA,ha⟩ ⟨hB,hb⟩ he,
    ⟨j,rfl,hA,ha⟩,k,rfl,hB,hb⟩))

end
end R65.Rate.Graph
