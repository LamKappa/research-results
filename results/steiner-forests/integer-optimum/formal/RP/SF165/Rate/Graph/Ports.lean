import RP.SF165.Rate.Graph.Zone

namespace R65.Rate.Graph.Zone
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M} {h e : E}

def ports (Z : Zone G h) (right : Bool) :=
  if right then (if Z.R=G.verts then {h} else wall G h Z.R)
  else (if Z.L=∅ then {h} else wall G h Z.L)

def tip (Z : Zone G h) (right : Bool) (i : E) :=
  if right then
    if i=h then G.b h else if G.a i ∈ Z.R then G.a i else G.b i
  else
    if i=h then G.a h else if G.a i ∈ Z.L then G.b i else G.a i

def inside (Z : Zone G h) : Finset E :=
  univ.filter fun i => i ≠ h ∧ G.a i ∈ Z.nodes ∧ G.b i ∈ Z.nodes

@[simp] theorem mem_inside {Z : Zone G h} :
    e ∈ Z.inside ↔ e ≠ h ∧ G.a e ∈ Z.nodes ∧ G.b e ∈ Z.nodes := by simp [inside]

theorem port_sum (Z : Zone G h) (c : Code G v) (right : Bool) :
    ∑ i ∈ Z.ports right,v i = v h := by
  cases right
  · simp only [ports,Bool.false_eq_true,ite_false]
    split
    · exact sum_singleton ..
    next hn => exact c.wall_sum (Z.lower.resolve_left hn)
  simp only [ports,ite_true]
  split
  · exact sum_singleton ..
  next hn => exact c.wall_sum (Z.upper.resolve_left hn)

theorem port_form (Z : Zone G h) (right : Bool) :
    Z.ports right = {h} ∨ ∃ S, Shore G h S ∧ Z.ports right = wall G h S := by
  cases right
  · simp only [ports,Bool.false_eq_true,ite_false]
    split
    · exact .inl rfl
    next hn => exact .inr ⟨_,Z.lower.resolve_left hn,rfl⟩
  simp only [ports,ite_true]
  split
  · exact .inl rfl
  next hn => exact .inr ⟨_,Z.upper.resolve_left hn,rfl⟩

theorem port_count (Z : Zone G h) (right : Bool) :
    (Z.ports right).card = 1 ∨ (Z.ports right).card = 2 := by
  rcases Z.port_form right with he|⟨S,hS,he⟩
  · exact .inl (by rw [he,card_singleton])
  exact .inr (by rw [he]; exact hS.pair_card)

theorem leftH (Z : Zone G h) : h ∈ Z.ports false ↔ G.a h ∈ Z.nodes := by
  simp only [ports,Bool.false_eq_true,ite_false,mem_nodes,Z.r_left,true_and]
  split
  next he => simp [he]
  next he => simp [(Z.lower.resolve_left he).left]
theorem rightH (Z : Zone G h) : h ∈ Z.ports true ↔ G.b h ∈ Z.nodes := by
  simp only [ports,ite_true,mem_nodes,Z.l_not_right,not_false_eq_true,and_true]
  split
  next he => simp [he,G.b_mem]
  next he => simp [(Z.upper.resolve_left he).right]

theorem left_mem (Z : Zone G h) (he : e ≠ h) : e ∈ Z.ports false ↔ e ∈ G.cut Z.L := by
  by_cases hL : Z.L=∅
  · simp [ports,hL,he]
  simp [ports,hL,he]
theorem right_mem (Z : Zone G h) (he : e ≠ h) : e ∈ Z.ports true ↔ e ∈ G.cut Z.R := by
  by_cases hR : Z.R=G.verts
  · simp [ports,hR,he,G.a_mem,G.b_mem]
  simp [ports,hR,he]

theorem separate (Z : Zone G h) (c : Code G v) (he : e ≠ h)
    (hl : e ∈ G.cut Z.L) (hr : e ∈ G.cut Z.R) : False := by
  have hL : Z.L ≠ ∅ := by intro h; simp [h] at hl
  have hR : Z.R ≠ G.verts := by intro h; simp [h,G.a_mem,G.b_mem] at hr
  have eq := c.same_wall (e:=e) (Z.lower.resolve_left hL) (Z.upper.resolve_left hR)
    (mem_wall.mpr ⟨he,hl⟩) (mem_wall.mpr ⟨he,hr⟩)
  exact Z.less.2 eq.ge

theorem tip_in (Z : Zone G h) (c : Code G v) {r : Bool} (ha : e ∈ Z.ports r) :
    Z.tip r e ∈ Z.nodes := by
  rcases eq_or_ne e h with rfl|he
  · cases r
    · simpa [tip] using Z.leftH.mp ha
    simpa [tip] using Z.rightH.mp ha
  cases r
  · have hl := (Z.left_mem he).mp ha
    have hr := G.outside.mp (Z.separate c he hl)
    have hx := G.mem_cut.mp hl
    by_cases hm : G.a e ∈ Z.L
    · have h := hr.mp (Z.less.1 hm)
      simp only [tip,Bool.false_eq_true,ite_false,he,hm,ite_true,mem_nodes]
      exact ⟨h,fun h' => hx (iff_of_true hm h')⟩
    have h : G.b e ∈ Z.L := by tauto
    simp only [tip,Bool.false_eq_true,ite_false,he,hm,mem_nodes]
    exact ⟨hr.mpr (Z.less.1 h),not_false⟩
  have hr := (Z.right_mem he).mp ha
  have hl := G.outside.mp (show e ∉ G.cut Z.L from fun h => Z.separate c he h hr)
  have hx := G.mem_cut.mp hr
  by_cases hm : G.a e ∈ Z.R
  · simp only [tip,ite_true,he,ite_false,hm,mem_nodes]
    exact ⟨trivial,fun h' => hx (iff_of_true hm (Z.less.1 (hl.mp h')))⟩
  have h : G.b e ∈ Z.R := by tauto
  simp only [tip,ite_true,he,ite_false,hm,mem_nodes]
  exact ⟨h,fun h' => hm (Z.less.1 (hl.mpr h'))⟩

end
end R65.Rate.Graph.Zone
