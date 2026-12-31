import RP.SF165.Rate.Graph.Ports

namespace R65.Rate.Graph
open R67 Finset Submodule
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e : E}

def rim (v : E → M) (h : E) := univ.filter fun e => e=h ∨ Buddy v h e
def whole (v : E → M) (h : E) := rows v (rim v h)
def ordinary (v : E → M) (h : E) := (whole v h).mkQ ∘ v

omit [Module Bit M] in
@[simp] theorem mem_rim : e ∈ rim v h ↔ e=h ∨ Buddy v h e := by simp [rim]
theorem h_mem (v : E → M) (h : E) : v h ∈ whole v h :=
  row_mem v (mem_rim.mpr (.inl rfl))

namespace Zone
variable {Z : Zone G h}

theorem port_rim (c : Code G v) {r : Bool} (he : e ∈ Z.ports r) : e ∈ rim v h := by
  rcases Z.port_form r with ha|⟨S,hs,ha⟩
  · exact mem_rim.mpr (.inl (mem_singleton.mp (ha ▸ he)))
  exact mem_rim.mpr (.inr (c.wall_iff.mpr ⟨S,hs,ha ▸ he⟩))

theorem inside_not (c : Code G v) (he : e ∈ Z.inside) : e ∉ rim v h := by
  obtain ⟨hn,ha,hb⟩ := mem_inside.mp he
  rw [mem_rim]
  rintro (h|h)
  · exact hn h
  obtain ⟨S,hs,hb'⟩ := c.wall_iff.mp h
  exact (G.mem_cut.mp (mem_wall.mp hb').2) (Z.same ha hb hs)

theorem contains (c : Code G v) (he : e ∉ rim v h) (ha : G.a e ∈ Z.nodes) : e ∈ Z.inside := by
  have hn : e ≠ h := fun h => he (mem_rim.mpr (.inl h))
  have bar (S : Finset V) (hs : Shore G h S) : G.a e ∈ S ↔ G.b e ∈ S :=
    G.outside.mp fun hc => he (mem_rim.mpr
      (.inr (c.wall_iff.mpr ⟨S,hs,mem_wall.mpr ⟨hn,hc⟩⟩)))
  refine mem_inside.mpr ⟨hn,ha,mem_nodes.mpr ⟨?_,?_⟩⟩
  · rcases Z.upper with hu|hu
    · rw [hu]; exact G.b_mem _
    exact (bar _ hu).mp (mem_nodes.mp ha).1
  rcases Z.lower with hl|hl
  · simp [hl]
  exact fun hh => (mem_nodes.mp ha).2 ((bar _ hl).mpr hh)

theorem exists_block (c : Code G v) (he : e ∉ rim v h) :
    ∃ Z : Zone G h, e ∈ Z.inside := by
  obtain ⟨Z,hZ⟩ := c.block h (G.a_mem e)
  exact ⟨Z,contains c he hZ⟩

def along (Z : Zone G h) (S : Finset V) : Finset E := Z.inside ∩ G.cut S
def attached (Z : Zone G h) (r : Bool) (S : Finset V) :=
  (Z.ports r).filter fun i => Z.tip r i ∈ S

@[simp] theorem mem_along {S : Finset V} :
    e ∈ Z.along S ↔ e ∈ Z.inside ∧ e ∈ G.cut S := mem_inter

@[simp] theorem mem_attached {r : Bool} {S : Finset V} :
    e ∈ Z.attached r S ↔ e ∈ Z.ports r ∧ Z.tip r e ∈ S := mem_filter

theorem side_bound (Z : Zone G h) (r : Bool) (S : Finset V) :
    (Z.attached r S).card ≤ 2 := by
  have hh := card_le_card (show Z.attached r S ⊆ Z.ports r from filter_subset ..)
  rcases Z.port_count r with he|he <;> omega

theorem side_split (Z : Zone G h) (c : Code G v) (r : Bool) (S : Finset V) :
    Z.attached r (Z.nodes \ S) = Z.ports r \ Z.attached r S := by
  ext i
  by_cases he : i ∈ Z.ports r
  · simp [he,Z.tip_in c he]
  simp [he]

theorem along_flip (Z : Zone G h) (S : Finset V) :
    Z.along (Z.nodes \ S) = Z.along S := by
  ext i
  by_cases he : i ∈ Z.inside
  · have hu := mem_inside.mp he
    simp only [mem_along,Ends.mem_cut,mem_sdiff,hu.2.1,hu.2.2]
    tauto
  simp [he]

theorem along_restrict (Z : Zone G h) (S : Finset V) :
    Z.along (Z.nodes ∩ S) = Z.along S := by
  ext i
  by_cases he : i ∈ Z.inside
  · have hu := mem_inside.mp he
    simp only [mem_along,Ends.mem_cut,mem_inter,hu.2.1,hu.2.2,true_and]
  simp [he]

end Zone
end
end R65.Rate.Graph
