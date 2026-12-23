import Candidate.Segments
namespace OnlineRTSP.Route
variable {V A : Type} {u v w : Series V} {e : List (Arc V)}

inductive Weave : Series V → Series V → Series V → List (Arc V) → Prop where
  | empty : Weave [] [] [] []
  | left {u v w : Series V} {e : List (Arc V)} (p : Leg V) (r : Weave u v w e) : Weave (p::u) v (p::w) e
  | right {u v w : Series V} {e : List (Arc V)} (p : Leg V) (r : Weave u v w e) : Weave u (p::v) (p::w) e
  | joinL {u v w : Series V} {e : List (Arc V)} {p q : Leg V} (c : p.1=q.1) (r : Weave u v (q::w) e) :
      Weave (p::u) v (glue p q::w) (seam p q::e)
  | joinR {u v w : Series V} {e : List (Arc V)} {p q : Leg V} (c : p.1=q.1) (r : Weave u v (q::w) e) :
      Weave u (p::v) (glue p q::w) (seam p q::e)

theorem Weave.swap (h : Weave u v w e) : Weave v u w e := by
  induction h with
  | empty => exact .empty
  | left p _ ih => exact .right p ih
  | right p _ ih => exact .left p ih
  | joinL c _ ih => exact .joinR c ih
  | joinR c _ ih => exact .joinL c ih

theorem Weave.size (h : Weave u v w e) : u.length+v.length=w.length+e.length := by
  induction h <;> simp only [List.length_cons,List.length_nil] at * <;> omega

theorem swap_two (x y z : List A) : (x++(y++z)).Perm (y++(x++z)) := by
  rw [←List.append_assoc,←List.append_assoc]
  exact List.perm_append_comm.append_right _

theorem marks_cons (p : Leg V) (a : Series V) : placements (p::a)=marks p++placements a := rfl
theorem arcs_cons (p : Leg V) (a : Series V) : roads (p::a)=arcs p++roads a := rfl

theorem Weave.items (h : Weave u v w e) : (placements w).Perm (placements u++placements v) := by
  induction h with
  | empty => exact .nil
  | left p _ ih =>
    rw [marks_cons,marks_cons,List.append_assoc]
    exact ih.append_left _
  | right p _ ih =>
    rw [marks_cons,marks_cons]
    exact (ih.append_left _).trans (swap_two ..)
  | joinL c _ ih =>
    rw [marks_cons,glue_marks c,marks_cons,List.append_assoc,List.append_assoc]
    exact ih.append_left _
  | joinR c _ ih =>
    rw [marks_cons,glue_marks c,marks_cons,List.append_assoc]
    exact (ih.append_left _).trans (swap_two ..)

theorem Weave.edges (h : Weave u v w e) : (roads w).Perm (e++(roads u++roads v)) := by
  induction h with
  | empty => exact .nil
  | left p _ ih =>
    rw [arcs_cons,arcs_cons,List.append_assoc (arcs p)]
    exact (ih.append_left _).trans (swap_two ..)
  | right p _ ih =>
    rw [arcs_cons,arcs_cons]
    exact (ih.append_left _).trans ((swap_two ..).trans
      (List.Perm.append_left _ (swap_two ..)))
  | @joinL u v w e p q c _ ih =>
    rw [arcs_cons,glue_arcs c,arcs_cons,List.append_assoc,List.cons_append,
      List.cons_append,List.append_assoc (arcs p)]
    apply List.perm_middle.trans
    exact ((ih.append_left _).trans (swap_two ..)).cons _
  | @joinR u v w e p q c _ ih =>
    rw [arcs_cons,glue_arcs c,arcs_cons,List.append_assoc,List.cons_append,List.cons_append]
    apply List.perm_middle.trans
    exact ((ih.append_left _).trans ((swap_two ..).trans (List.Perm.append_left _ (swap_two ..)))).cons _

theorem cons_match {a b : A} {l m : List A} (x : a=b) (y : l=m) :
    a::l=b::m := by rw [x,y]

theorem Weave.replace {u' v' : Series V} (h : Weave u v w e)
    (leftSig : signature u'=signature u) (rightSig : signature v'=signature v) :
    ∃ w', Weave u' v' w' e ∧ signature w'=signature w := by
  induction h generalizing u' v' with
  | empty =>
    simp [signature] at leftSig rightSig
    subst u';subst v';exact ⟨_,.empty,rfl⟩
  | left p _ ih =>
    cases u' with
    | nil => contradiction
    | cons a l =>
      obtain ⟨x,r⟩ := List.cons.inj leftSig
      obtain ⟨_,s,e⟩ := ih r rightSig
      exact ⟨_,.left a s,cons_match x e⟩
  | right p _ ih =>
    cases v' with
    | nil => contradiction
    | cons a l =>
      obtain ⟨x,r⟩ := List.cons.inj rightSig
      obtain ⟨_,s,e⟩ := ih leftSig r
      exact ⟨_,.right a s,cons_match x e⟩
  | @joinL u v w e p q c _ ih =>
    cases u' with
    | nil => contradiction
    | cons a l =>
      obtain ⟨x,r⟩ := List.cons.inj leftSig
      obtain ⟨m,s,b⟩ := ih r rightSig
      cases m with
      | nil => contradiction
      | cons z t =>
        obtain ⟨y,b'⟩ := List.cons.inj b
        have co := (port_eq.mp x).1.trans (c.trans (port_eq.mp y).1.symm)
        have edge : seam p q=seam a z := by
          rw [seam,seam];have := port_eq.mp x;have := port_eq.mp y;grind
        rw [edge]
        refine ⟨_,.joinL co s,cons_match ?_ b'⟩
        rw [glued,glued];have := port_eq.mp x;have := port_eq.mp y;grind
  | @joinR u v w e p q c _ ih =>
    cases v' with
    | nil => contradiction
    | cons a l =>
      obtain ⟨x,r⟩ := List.cons.inj rightSig
      obtain ⟨m,s,b⟩ := ih leftSig r
      cases m with
      | nil => contradiction
      | cons z t =>
        obtain ⟨y,b'⟩ := List.cons.inj b
        have co := (port_eq.mp x).1.trans (c.trans (port_eq.mp y).1.symm)
        have edge : seam p q=seam a z := by
          rw [seam,seam];have := port_eq.mp x;have := port_eq.mp y;grind
        rw [edge]
        refine ⟨_,.joinR co s,cons_match ?_ b'⟩
        rw [glued,glued];have := port_eq.mp x;have := port_eq.mp y;grind

end OnlineRTSP.Route
