import Candidate.OpenProjection
namespace OnlineRTSP.Route
open Network
variable {V : Type} {o j x : V} {u v X : List V} {R : V → Bool}

def joined (o j : V) (u v : List V) : Series V := [(true,o,u),(false,j,v)]

theorem joined_head (o j : V) (u v : List V) (x : V) :
    (true,x) ∈ placements (joined o j u v) ↔ x ∈ o::u := by
  simp [joined,placements,marks,nodes]

theorem joined_tail (o j : V) (u v : List V) (x : V) :
    (false,x) ∈ placements (joined o j u v) ↔ x ∈ j::v := by
  simp [joined,placements,marks,nodes]

theorem joined_prices (d : Space V) (o j : V) (u v : List V) :
    toll d true (joined o j u v)=length d o u ∧
    toll d false (joined o j u v)=length d j v ∧
    work d (joined o j u v)=length d o u+length d j v := by
  have e : ∀ c, toll d c []=0 := fun _ => rfl
  rw [split_fare]
  simp [joined,toll_cons,leg_eq,e,head,Rat.add_zero,Rat.zero_add]

theorem joined_legal (a : o ∈ X) (b : j ∈ X) (u0 : u ⊆ X) (v0 : v ⊆ X)
    (endU : endpoint o u=j) (endV : endpoint j v=o)
    (cover : ∀ x ∈ X, x ∈ o::u ∨ x ∈ j::v) (need : ∀ x ∈ X, R x=true → x ∈ j::v) :
    Routing X R o j (joined o j u v) := by
  have sub {y : V} {l : List V} (e : y ∈ X) (f : l ⊆ X) : y::l ⊆ X := by
    intro x m;rcases List.mem_cons.mp m with rfl|m
    · exact e
    · exact f m
  constructor
  · simp [joined,signature,endpoints,port,head,last,endU,endV]
  · rintro ⟨c,x⟩ m
    cases c
    · exact sub b v0 ((joined_tail ..).mp m)
    · exact sub a u0 ((joined_head ..).mp m)
  · intro x m
    rcases cover x m with p|p
    · exact ⟨true,(joined_head ..).mpr p⟩
    · exact ⟨false,(joined_tail ..).mpr p⟩
  · exact fun x m h => (joined_tail ..).mpr (need x m h)

theorem Routing.extract {w : Series V} (f : Routing X R o j w) :
    ∃ u v, w=joined o j u v ∧ endpoint o u=j ∧ endpoint j v=o ∧ u ⊆ X ∧ v ⊆ X := by
  have h := f.fixed
  match w with
  | [] => contradiction
  | [_] => simp [signature,endpoints] at h
  | (c,x,u)::(d,y,v)::tail =>
    simp only [signature,List.map_cons,endpoints,port,head,last,List.cons.injEq,Prod.mk.injEq,
      List.map_eq_nil_iff] at h
    obtain ⟨⟨rfl,rfl,a⟩,⟨rfl,rfl,b⟩,rfl⟩ := h
    refine ⟨u,v,rfl,a,b,?_,?_⟩
    · exact fun t m => f.localPath (true,t) ((joined_head ..).mpr (.tail _ m))
    · exact fun t m => f.localPath (false,t) ((joined_tail ..).mpr (.tail _ m))

end OnlineRTSP.Route
