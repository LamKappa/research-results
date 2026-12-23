import Candidate.Weaving
namespace OnlineRTSP.Route

variable {V : Type} {p q : Leg V} {l u v : Series V} {e : List (Arc V)}
    {c : V → Bool} {b : Bool}

def Uniform (c : V → Bool) (z : Bool) (p : Leg V) := ∀ v ∈ nodes p, c v=z
def OnSide (c : V → Bool) (z : Bool) (l : Series V) := ∀ p ∈ l, Uniform c z p
def crosses (c : V → Bool) (a : Arc V) := c a.2.1 != c a.2.2

theorem OnSide.mark (h : OnSide c b l) {x} (m : x ∈ placements l) : c x.2=b := by
  obtain ⟨p,s,t⟩ := List.mem_flatMap.mp m
  exact h p s _ (in_marks.mp t).2

theorem OnSide.cons (h : OnSide c b l) (f : Uniform c b p) : OnSide c b (p::l) := by
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact f
  · exact h _ m

theorem Uniform.left (h : Uniform c b p) : c (head p)=b := h _ (starts p)
theorem Uniform.right (h : Uniform c b p) : c (last p)=b := h _ (ends p)

theorem split_piece (c : V → Bool) (p : Leg V) :
    Uniform c (c (head p)) p ∨
    ∃ r t, p=glue r t ∧ r.1=t.1 ∧ Uniform c (c (head p)) r ∧
      c (last r)≠c (head t) := by
  rcases p with ⟨color,x,l⟩
  induction l generalizing x with
  | nil => left;intro v m;rcases List.mem_singleton.mp m with rfl;rfl
  | cons y l ih =>
    by_cases z : c x=c y
    · rcases ih y with h|⟨r,t,w,j,a,b⟩
      · left;intro v m
        rcases List.mem_cons.mp m with rfl|m
        · rfl
        · exact (h _ m).trans z.symm
      · right
        let u : Leg V := (r.1,x,nodes r)
        have d : (color,x,y::l)=glue u t := by
          have first : color=r.1 := (Prod.mk.inj w).1
          have tail : y::l=nodes r++nodes t := congrArg nodes w
          rw [first,tail];rfl
        refine ⟨u,t,d,j,?_,b⟩
        intro v m;rcases List.mem_cons.mp m with rfl|e
        · rfl
        · exact (a _ e).trans z.symm
    · right
      refine ⟨(color,x,[]),(color,y,l),rfl,rfl,?_,z⟩
      intro v m;rcases List.mem_singleton.mp m with rfl;rfl

structure Division (c : V → Bool) (l u v : Series V) (e : List (Arc V)) : Prop where
  order : Weave u v l e
  left : OnSide c true u
  right : OnSide c false v
  mixed : ∀ x ∈ e, crosses c x=true

theorem Division.add (h : Division c l u v e) (z : Uniform c (c (head p)) p) :
    ∃ a b f, Division c (p::l) a b f := by
  cases t : c (head p) <;> rw [t] at z
  · exact ⟨_,_,_,⟨h.order.right p,h.left,h.right.cons z,h.mixed⟩⟩
  · exact ⟨_,_,_,⟨h.order.left p,h.left.cons z,h.right,h.mixed⟩⟩

theorem Division.glue (h : Division c (q::l) u v e) (matchColor : p.1=q.1)
    (z : Uniform c b p) (cross : c (last p)≠c (head q)) :
    ∃ a b f, Division c (Route.glue p q::l) a b f := by
  have mixed (x) (m : x ∈ seam p q::e) : crosses c x=true := by
    rcases List.mem_cons.mp m with rfl|m
    · simp [crosses,seam,cross]
    · exact h.mixed _ m
  cases b
  · exact ⟨_,_,_,⟨.joinR matchColor h.order,h.left,h.right.cons z,mixed⟩⟩
  · exact ⟨_,_,_,⟨.joinL matchColor h.order,h.left.cons z,h.right,mixed⟩⟩

theorem divide (c : V → Bool) (l : Series V) :
    ∃ a b f, Division c l a b f := by
  suffices h : ∀ n (u : Series V), (placements u).length ≤ n → ∃ a b f, Division c u a b f from
    h _ _ (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro u len
    have t := count u
    have eq : u=[] := List.eq_nil_of_length_eq_zero (by omega)
    subst u
    exact ⟨[],[],[],.empty,by simp [OnSide],by simp [OnSide],by simp⟩
  | succ n ih =>
    intro u len
    cases u with
    | nil => exact ih [] (Nat.zero_le n)
    | cons p u =>
      rcases split_piece c p with z|⟨r,t,rfl,j,a,b⟩
      · have h : (placements u).length ≤ n := by
          rw [marks_cons,List.length_append,length_marks] at len;omega
        obtain ⟨_,_,_,d⟩ := ih u h
        exact d.add z
      · have h : (placements (t::u)).length ≤ n := by
          rw [marks_cons,glue_marks j,List.length_append,List.length_append,length_marks] at len
          rw [marks_cons,List.length_append];omega
        obtain ⟨_,_,_,d⟩ := ih (t::u) h
        exact d.glue j a b

end OnlineRTSP.Route
