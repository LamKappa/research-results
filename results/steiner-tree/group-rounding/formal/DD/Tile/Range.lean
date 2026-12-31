import DD.Tile.Roles

namespace DD.Tile
open Kind

structure Layout (a : Job) : Prop where
  inner : a.j ≠ T
  parent : a.ty = N ∨ a.ty = Z
  high : a.ty = N → a.i ≠ Z ∧ a.j ≠ Z
  slot : a.slot < a.ty.last + 4
  admitted : a.delay → a.unary
  unary : a.unary → a.way < a.unaries ∧ a.special = false ∧ a.left = 0 ∧ a.right = 0
  coordinate : ¬a.unary → a.way < a.coord
  typed : ¬a.unary → a.typed → a.left < 4 ∧ a.right < 4 ∧ a.special = false
  ordinary : ¬a.unary → ¬a.typed → a.left = 0 ∧ a.right = 0 ∧ (a.special → a.handler a.way)

namespace Layout
variable {a : Job} (h : Layout a)
include h

theorem role : a.ty ∈ Role.types a.i a.j := by
  rw [Role.types]
  split
  · rename_i e
    rcases h.parent with t|t
    · obtain ⟨x,y⟩ := h.high t
      simp [x,y] at e
    · simp [t]
  · rcases h.parent with t|t <;> simp [t]

theorem allow : a.allow = true := by
  by_cases c : a.delay
  · simp [Role.allow,h.admitted c]
  · simp [Role.allow,c]

theorem which (hu : ¬a.unary) : a ∈ Job.directions a.toRole a.way := by
  unfold Job.directions
  by_cases t : a.typed
  · rw [ite_eq_left (show (a.way == 2 && a.lo) = true from t)]
    obtain ⟨l,r,s⟩ := h.typed hu t
    refine List.mem_flatMap.mpr ⟨a.left,List.mem_range.mpr l,
      List.mem_map.mpr ⟨a.right,List.mem_range.mpr r,?_⟩⟩
    rw [←s]
  · rw [ite_eq_right (show (a.way == 2 && a.lo) ≠ true from t)]
    obtain ⟨l,r,s⟩ := h.ordinary hu t
    have eq : (⟨a.toRole,a.way,a.special,0,0⟩ : Job) = a :=
      congrArg₂ (Job.mk a.toRole a.way a.special) l.symm r.symm
    split
    · by_cases w : a.special
      · apply List.mem_cons_of_mem
        rw [←w,eq];exact List.mem_singleton_self _
      · have e : a.special = false := by simpa using w
        rw [←e,eq];exact List.mem_cons_self ..
    · rename_i k
      have e : a.special = false := by simpa using mt s k
      rw [←e,eq];exact List.mem_singleton_self _

theorem row : a ∈ Job.list a.toRole := by
  rw [Job.list];simp only [h.allow,Bool.not_true,Bool.false_eq_true,ite_false]
  split
  · rename_i u
    obtain ⟨hw,z,l,r⟩ := h.unary u
    refine List.mem_map.mpr ⟨a.way,List.mem_range.mpr hw,?_⟩
    rw [←z]
    exact congrArg₂ (Job.mk a.toRole a.way a.special) l.symm r.symm
  · rename_i u
    exact List.mem_flatMap.mpr ⟨a.way,List.mem_range.mpr (h.coordinate u),h.which u⟩

theorem member : a ∈ Job.pool := by
  have i : a.i ∈ Kind.all := by cases a.i <;> simp [Kind.all]
  have j : a.j ∈ Kind.inner := by
    have b := h.inner;cases c : a.j <;> simp [Kind.inner];exact b c
  exact List.mem_flatMap.mpr ⟨a.i,i,List.mem_flatMap.mpr ⟨a.j,j,List.mem_flatMap.mpr
    ⟨a.ty,h.role,List.mem_flatMap.mpr ⟨a.slot,List.mem_range.mpr h.slot,h.row⟩⟩⟩⟩

theorem row_limit : a.key < 58 := by
  have e := h.slot
  rcases h.parent with t|t <;>
    simp [Role.key,Kind.code,t,Kind.last] at e ⊢ <;> omega

end Layout
end DD.Tile
