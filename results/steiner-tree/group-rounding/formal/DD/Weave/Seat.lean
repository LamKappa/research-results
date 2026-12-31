import DD.Weave.Shared
import DD.Weave.Note
import DD.Weave.Entry
namespace DD.Weave
open KSum Price Early Budget Tile Twig
noncomputable section
variable {V ι : Type} [DecidableEq V] {A : World V ι}
  {c : Site V}

omit [DecidableEq V] in
theorem remainL (c : Site V) : face c.left c.u + excess c.i.near c.a = c.a :=
  (arm_eq _ _).1.symm
omit [DecidableEq V] in
theorem remainR (c : Site V) : face c.right c.v' + excess c.j.near c.b = c.b :=
  (arm_eq _ _).1.symm

omit [DecidableEq V] in
theorem model_o (c : Site V) (f : ℝ) : (c.nominal f).o = c.o := by
  have d : (c.nominal f).d = c.d :=
    congrArg (fun q => min q c.z) (Site.OK.k_eq (c:=c) _).symm
  rw [Geo.o,d];rfl

theorem match_joint (h : c.OK A) (f : ℝ) :
    Job.multiple (c.nominal f) = Late.joint c.i c.a c.j c.b ∧
    Job.clip (c.nominal f) = span c := by
  rw [Job.multiple,Late.joint,Job.clip,model_o]
  change min (min c.u c.v') (max 0 (max (c.v'-face c.left c.u) (c.u-face c.right c.v'))) =
    min (min c.u c.v') (max 0 (max (c.v'-c.a) (c.u-c.b))) ∧
    min c.o (max 0 (c.left - max (face c.left c.u) (face c.right c.v'))) = _
  by_cases k : 0 < min c.u c.v'
  · have u := exact_length (t:=c.i) (w:=c.a) ((lt_min_iff.mp k).1)
    have v := exact_length (t:=c.j) (w:=c.b) ((lt_min_iff.mp k).2)
    have i := remainL c
    have j := remainR c
    rw [u,add_zero] at i
    rw [v,add_zero] at j
    rw [i,j];exact ⟨rfl,rfl⟩
  · have x := h.overlap_range
    have l := le_min x.2.1 x.2.2.1
    have z : c.o = 0 := le_antisymm (l.trans (le_of_not_gt k)) x.1
    have aux (t : ℝ) : min (min c.u c.v') (max 0 t) = min c.u c.v' :=
      min_eq_left ((le_of_not_gt k).trans (le_max_left ..))
    rw [aux,aux,span,z,min_eq_left (le_max_left ..),min_eq_left (le_max_left ..)]
    exact ⟨rfl,rfl⟩

theorem cherry_both (h : c.OK A) (x : Late.cherry c.i) (y : Late.cherry c.j) :
    c.lenL+c.lenR = |min c.u c.z-min c.v' c.z| := by
  have l := Late.cherry_height x h.part.left.legal h.part.legal.2.1
  have r := Late.cherry_height y h.part.right.legal h.part.legal.2.2.2
  rw [Site.lenL,Site.lenR,Site.levelL,Site.levelR,l,r,zero_add,add_zero,abs_eq_max_neg]
  simp only [min_def,max_def]
  split_ifs <;> linarith
end
end DD.Weave
