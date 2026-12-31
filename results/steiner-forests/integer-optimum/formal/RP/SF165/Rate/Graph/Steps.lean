import RP.SF165.Rate.Graph.Detector
import RP.SF165.Rate.Graph.Bridge
namespace R65.Rate.Graph
open R67 Finset
noncomputable section
open scoped Classical
variable {V E M : Type} [AddCommGroup M] [Module Bit M] [DecidableEq V]
  [DecidableEq E] [Fintype E] {G : Ends V E} {v : E → M}
  {h g i : E} {Z U : Zone G h} {S : Finset V}

namespace Zone
omit [DecidableEq E] in
theorem left_le (Z : Zone G h) : Z.L ⊆ Z.R := Z.less.1
omit [DecidableEq E] in
theorem comparable (c : Code G v) (Z U : Zone G h) : Z.L ⊆ U.L ∨ U.L ⊆ Z.L := by
  rcases Z.lower with he|ha
  · left;rw [he]; exact empty_subset _
  rcases U.lower with he|hb
  · right;rw [he];exact empty_subset _
  exact c.chain ha hb

omit [DecidableEq E] in
theorem before_of_lt (hs : Z.L ⊂ U.L) : Z.R ⊆ U.L := by
  have hu : U.L ≠ ∅ := by
    intro h
    exact hs.2 (by rw [h]; exact empty_subset _)
  exact (Z.consecutive U.L (U.lower.resolve_left hu)).resolve_left hs.2

omit [DecidableEq E] in
theorem eq_of_left (he : Z.L = U.L) : Z = U := by
  have aux {A B : Zone G h} (e : A.L=B.L) : A.R ⊆ B.R := by
    rcases B.upper with hh|hh
    · rw [hh];exact A.top_sub
    exact (A.consecutive _ hh).resolve_left fun hu => B.less.2 (e ▸ hu)
  exact Zone.ext he (Subset.antisymm (aux he) (aux he.symm))

omit [DecidableEq E] in
theorem apart (c : Code G v) (hne : Z ≠ U) : Z.R ⊆ U.L ∨ U.R ⊆ Z.L := by
  rcases comparable c Z U with hu|hu
  · exact .inl (before_of_lt ⟨hu,fun h => hne (eq_of_left (Subset.antisymm hu h))⟩)
  exact .inr (before_of_lt ⟨hu,fun h => hne (eq_of_left (Subset.antisymm h hu))⟩)

theorem left_shore (hi : i ∈ Z.ports false) (hn : i ≠ h) :
    Shore G h Z.L ∧ i ∈ wall G h Z.L := by
  have ht := (Z.left_mem hn).mp hi
  have he : Z.L ≠ ∅ := by intro he; simp [he] at ht
  exact ⟨Z.lower.resolve_left he,mem_wall.mpr ⟨hn,ht⟩⟩

theorem right_shore (hi : i ∈ Z.ports true) (hn : i ≠ h) :
    Shore G h Z.R ∧ i ∈ wall G h Z.R := by
  have ht := (Z.right_mem hn).mp hi
  have he : Z.R ≠ G.verts := by intro he; simp [he,G.a_mem,G.b_mem] at ht
  exact ⟨Z.upper.resolve_left he,mem_wall.mpr ⟨hn,ht⟩⟩

end Zone
namespace Gauges
variable (d : Gauges G v h)

theorem bridge_read (c : Code G v) (P : Finset V → Prop) [DecidablePred P]
    (hg : U.Bridge v g) : d.aggregate P (v g) =
      (if P U.L then 1 else 0)+(if P U.R then 1 else 0) := by
  obtain ⟨i,hi,j,hj,hn,hn',eq⟩ := Zone.bridge_pair c hg
  obtain ⟨ha,ha'⟩ := Zone.left_shore hi hn
  obtain ⟨hb,hb'⟩ := Zone.right_shore hj hn'
  rw [eq,map_add,d.on_wall c P ha ha',d.on_wall c P hb hb']

def stepL (Z : Zone G h) := d.aggregate (fun S => S ⊆ Z.L)
def stepR (Z : Zone G h) := d.aggregate (fun S => Z.R ⊆ S)

theorem stepL_eval (c : Code G v) (U Z : Zone G h) (hg : U.Bridge v g) :
    d.stepL Z (v g) = if U=Z then 1 else 0 := by
  rw [stepL,d.bridge_read c _ hg]
  by_cases hu : U=Z
  · subst U; simp [Z.less.2]
  rw [ite_eq_right hu]
  rcases Zone.apart c hu with hx|hx
  · rw [ite_eq_left (U.left_le.trans hx),ite_eq_left hx,bits_add]
  have hn : ¬ U.L ⊆ Z.L := fun h => Z.less.2 (hx.trans h)
  rw [ite_eq_right hn,ite_eq_right (show ¬U.R ⊆ Z.L from fun h => hn (U.left_le.trans h)),zero_add]

theorem stepR_eval (c : Code G v) (U Z : Zone G h) (hg : U.Bridge v g) :
    d.stepR Z (v g) = if U=Z then 1 else 0 := by
  rw [stepR,d.bridge_read c _ hg]
  by_cases hu : U=Z
  · subst U; simp [Z.less.2]
  rw [ite_eq_right hu]
  rcases Zone.apart c hu with hx|hx
  · have hn : ¬ Z.R ⊆ U.R := fun h => Z.less.2 (h.trans hx)
    rw [ite_eq_right (show ¬Z.R ⊆ U.L from fun h => hn (h.trans U.left_le)),ite_eq_right hn,zero_add]
  rw [ite_eq_left hx,ite_eq_left (hx.trans U.left_le),bits_add]

end Gauges
end
end R65.Rate.Graph
