import Candidate.CollectRuns
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}


def rooted (fixed need : List V) (F : Branch.Family V) :=
  ∀ v ∈ F, v.1 ∈ fixed ∧ v.2 ⊆ need

def foundIn (F : Branch.Family V) (x : V) := ∃ u ∈ F, x ∈ u.2

def coveredExcept (marks : List V) (F : Branch.Family V) (x : V) := x ∈ marks ∨ foundIn F x

def toBuy (d : Space V) (marks : List V) (e : Edge V) :=
  if e.2 ∈ marks then 0 else fare d e

def net (d : Space V) (marks : List V) (F : Branch.Family V) :=
  sumOn (Branch.carried F) (toBuy d marks)

theorem split_walk (d : Space V) (x : V) (marks : List V) (sub : l ⊆ need) :
    ∃ p F, p ⊆ need ∧ rooted marks need F ∧
      (∀ y ∈ l, y ∈ p ∨ coveredExcept marks F y) ∧
      length d x p+familyCost d F=sumOn (moves x l) (toBuy d marks) := by
  induction l generalizing x with
  | nil => exact ⟨[],[],by simp,by simp [rooted],by simp,by change (0:Rat)+0=0;grind⟩
  | cons y l ih =>
    obtain ⟨p,F,i,r,m,q⟩ := ih y (fun _ v => sub (.tail _ v))
    change ∃ p F, _ ∧ _ ∧ _ ∧ length d x p+familyCost d F=
      toBuy d marks (x,y)+sumOn (moves y l) (toBuy d marks)
    by_cases a : y ∈ marks
    · refine ⟨[],(y,p)::F,by simp,?_,?_,?_⟩
      · intro u n;rcases List.mem_cons.mp n with rfl|n
        · exact ⟨a,i⟩
        · exact r _ n
      · intro z n
        rcases List.mem_cons.mp n with rfl|n
        · exact .inr (.inl a)
        rcases m _ n with hit|b|⟨v,t,k⟩
        · exact .inr (.inr ⟨_,.head _,hit⟩)
        · exact .inr (.inl b)
        · exact .inr (.inr ⟨_,.tail _ t,k⟩)
      · rw [empty_length,family_cons,toBuy,ite_eq_left a];grind
    · refine ⟨y::p,F,?_,r,?_,?_⟩
      · intro v n;rcases List.mem_cons.mp n with rfl|n
        · exact sub (.head _)
        · exact i n
      · intro v n;rcases List.mem_cons.mp n with rfl|n
        · exact .inl (.head _)
        · exact (m _ n).imp (fun e => .tail _ e) id
      · rw [next_length,toBuy,ite_eq_right a,fare];dsimp only;grind

omit [DecidableEq V] in
theorem find_in_cons : foundIn ((x,l)::F) y ↔ y ∈ l ∨ foundIn F y := by
  simp [foundIn]

omit [DecidableEq V] in
theorem find_in_both : foundIn (F++G) y ↔ foundIn F y ∨ foundIn G y := by
  simp only [foundIn,List.mem_append];grind

theorem split_marks (d : Space V) (marks : List V) (e : rooted fixed need F) :
    ∃ G, rooted (marks++fixed) need G ∧
      (∀ y, foundIn F y → coveredExcept marks G y) ∧ familyCost d G=net d marks F := by
  induction F with
  | nil => exact ⟨[],by simp [rooted],by simp [foundIn],rfl⟩
  | cons p F ih =>
    obtain ⟨f,i⟩ := e _ (.head _)
    obtain ⟨l,G,q,r,v,c⟩ := split_walk d p.1 marks i
    obtain ⟨K,m,n,b⟩ := ih (fun _ a => e _ (.tail _ a))
    refine ⟨(p.1,l)::(G++K),?_,?_,?_⟩
    · intro a h;rcases List.mem_cons.mp h with rfl|h
      · exact ⟨List.mem_append_right _ f,q⟩
      rcases List.mem_append.mp h with h|h
      · exact ⟨List.mem_append_left _ (r _ h).1,(r _ h).2⟩
      · exact m _ h
    · intro y u
      rw [find_in_cons] at u
      rw [coveredExcept,find_in_cons,find_in_both]
      exact u.elim (fun a => (v _ a).elim (fun t => .inr (.inl t))
        (fun g => g.imp_right (fun y => .inr (.inl y))))
        (fun a => (n _ a).imp_right (fun y => .inr (.inr y)))
    · rw [family_cons,family_pair,b]
      conv => rhs;rw [net,Branch.carried,List.flatMap_cons,sum_append]
      change _=sumOn (moves p.1 p.2) (toBuy d marks)+net d marks F
      grind

end OnlineRTSP.Geo
