import Candidate.Offline2087.Chronology
namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network Blocks Quota Lattice

abbrev Stop (C V : Type) := C × V × V
abbrev Stops (C V : Type) := List (Stop C V)
variable {C V : Type}
def ports (l : Stops C V) := l.flatMap (fun t => [(t.1,t.2.1),(t.1,t.2.2)])
def colors (l : Stops C V) := l.map Prod.fst

inductive Joined (w : Paint C V) : V → Stops C V → V → Prop where
  | nil (x) : Joined w x [] x
  | cons {a b r : V} {i : C} {l : Stops C V}
      (head : Trail a (w i) b) (tail : Joined w b l r) : Joined w a ((i,a,b)::l) r

variable {a b r x : V} {w : Paint C V} {l : Stops C V} {i : C}
theorem split {u : List C} (h : Trail a (u.flatMap w) r) :
    ∃ l, Joined w a l r ∧ colors l=u := by
  induction u generalizing a with
  | nil =>
    rw [List.flatMap_nil] at h
    cases h;exact ⟨[],.nil _,rfl⟩
  | cons i u ih =>
    rw [List.flatMap_cons] at h
    obtain ⟨v,t,p⟩ := Trail.split h
    obtain ⟨l,b,m⟩ := ih p
    exact ⟨(i,a,v)::l,.cons t b,by rw [colors,List.map_cons];exact congrArg (i::·) m⟩

theorem Joined.trails (h : Joined w a l r) (k : (i,x,b)∈l) : Trail x (w i) b := by
  induction h with
  | nil => contradiction
  | cons u _ ih =>
    rcases List.mem_cons.mp k with e|n
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      exact u
    · exact ih n

theorem port_count (l : Stops C V) : (ports l).length=(colors l).length*2 := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change ([(z.1,z.2.1),(z.1,z.2.2)]++ports l).length=(z.1::colors l).length*2
    rw [List.length_append,ih,List.length_cons];simp;omega

theorem unique_port {i : C} {x y : Edge V} (u : (i,x)∈l) (v : (i,y)∈l)
    (nd : (colors l).Nodup) : x=y := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨p,k⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp u with q|m <;> rcases List.mem_cons.mp v with d|n
    · exact (Prod.mk.inj (q.trans d.symm)).2
    · obtain rfl := q
      exact False.elim (p (List.mem_map.mpr ⟨_,n,rfl⟩))
    · obtain rfl := d
      exact False.elim (p (List.mem_map.mpr ⟨_,m,rfl⟩))
    · exact ih m n k

variable [DecidableEq C]

theorem port_iff : x ∈ pins (ports l) i ↔ ∃ t, (i,t) ∈ l ∧ (x=t.1 ∨ x=t.2) := by
  simp only [has_pin,ports,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨k,p,q⟩,m,h⟩
    exact ⟨(p,q),by dsimp only at h ⊢;grind⟩
  · rintro ⟨⟨p,q⟩,m,h⟩
    exact ⟨(i,p,q),m,by dsimp only at h ⊢;grind⟩

theorem pins_iff (k : (i,a,b)∈l) (nd : (colors l).Nodup) :
    x∈pins (ports l) i ↔ x=a ∨ x=b := by
  rw [port_iff]
  constructor
  · rintro ⟨t,u,h⟩;rw [unique_port u k nd] at h;exact h
  · exact fun h => ⟨(a,b),k,h⟩

omit [DecidableEq C] in
theorem link_trail {g : Graph V} (z : Trail a g b) : Island.Linked g a b := by
  intro S c
  induction z with
  | nil => rfl
  | @step a b r l _ ih =>
    exact (c (a,b) (.head _)).trans (ih (fun _ m => c _ (.tail _ m)))

end Offline2087.Root
