import DD.Weave.Follow
import DD.Weave.Clearing
import DD.Weave.Seat

namespace DD.Weave
open KSum Price Twig Early Tile Tile.Kind Budget
noncomputable section

variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c : Site V} {a : Job} {p L : ℝ} {n : Note} {b : Geo}

structure Setting (A : World V ι) (c : Site V) (a : Job) (b : Geo) : Prop where
  twins : Twins A c
  config : Both a
  i : a.i = C ↔ Late.cherry c.i
  j : a.j = C ↔ Late.cherry c.j
  row : ∃ f, b = c.nominal f
  test : Signal.Twin a b
  waits : a.typed → a.left = backlogOf c.i ∧ a.right = backlogOf c.j
  budget : a.ty = Z → A.extra c.tree = 0

theorem here (h : Twins A c) (p0 : InBand p) (u : Legal A p c.tree c.w L n) :
    Setting A c (splitJob A p c n) (projected c n) := by
  refine ⟨h,h.twins_job u,beq_iff_eq.symm.trans (uses_cherry A p c.i),
    beq_iff_eq.symm.trans (uses_cherry A p c.j),⟨_,rfl⟩,h.output u,fun x => ⟨ite_eq_left x,ite_eq_left x⟩,?_⟩
  intro z
  exact (low_case p0 (lt_of_not_ge (fun o => child_below h.head.part (Finset.Subset.refl _) o z))).2

namespace Setting
variable (s : Setting A c a b)
include s

theorem w : b.w = face c.left c.u := by obtain ⟨_,rfl⟩ := s.row;rfl
theorem W : b.W = face c.right c.v' := by obtain ⟨_,rfl⟩ := s.row;rfl
theorem x : b.x = c.left := by obtain ⟨_,rfl⟩ := s.row;rfl
theorem y : b.y = c.right := by obtain ⟨_,rfl⟩ := s.row;rfl
theorem u : b.u = c.u := by obtain ⟨_,rfl⟩ := s.row;rfl
theorem v : b.v = c.v' := by obtain ⟨_,rfl⟩ := s.row;rfl
theorem z : b.z = c.z := by obtain ⟨_,rfl⟩ := s.row;rfl
theorem G : b.G = top c.left c.u := by obtain ⟨_,rfl⟩ := s.row;rfl
theorem H : b.H = top c.right c.v' := by obtain ⟨_,rfl⟩ := s.row;rfl
theorem g : b.g = c.g := by obtain ⟨_,rfl⟩ := s.row;rfl
theorem r : b.r = c.rho := by obtain ⟨_,rfl⟩ := s.row;rfl
theorem o : b.o = c.o := by obtain ⟨_,rfl⟩ := s.row;exact model_o .. 
theorem k : b.k = c.k := by obtain ⟨_,rfl⟩ := s.row;exact (Site.OK.k_eq _).symm
theorem clip : Job.clip b = span c := by
  obtain ⟨v,rfl⟩ := s.row;exact (match_joint s.twins.head v).2
theorem mult : Job.multiple b = Late.joint c.i c.a c.j c.b := by
  obtain ⟨v,rfl⟩ := s.row;exact (match_joint s.twins.head v).1
theorem c_i : (a.i == C) = Late.cherry c.i :=
  Bool.eq_iff_iff.mpr (beq_iff_eq.trans s.i)
theorem c_j : (a.j == C) = Late.cherry c.j :=
  Bool.eq_iff_iff.mpr (beq_iff_eq.trans s.j)

theorem debit_l (d : a.way = 0) :
    a.pathDebit b = tax a (face c.left c.u) 0 (Late.cherry c.i) := by
  simp [Job.pathDebit,Job.split,tax,d,s.w]
theorem debit_r (d : a.way = 1) :
    a.pathDebit b = tax a (face c.right c.v') c.g (Late.cherry c.j) := by
  simp [Job.pathDebit,Job.transitLoss,Job.split,tax,d,s.W,s.g,s.c_j]
theorem due_l (d : a.way = 0) : oncherry a b = port a c c.i c.a := by
  rw [oncherry,Job.crop,s.x,s.w,s.r,s.G,port]
  simp only [d,BEq.rfl,ite_true];rfl
theorem due_r (d : a.way = 1) : oncherry a b = port a c c.j c.b := by
  rw [oncherry,Job.crop,s.x,s.W,s.r,s.H,port]
  simp [d];rfl

end Setting
end
end DD.Weave
