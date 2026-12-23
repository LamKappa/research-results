import Candidate.RootSplits
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}

variable {l fixed need marks later line : List V} {F G : Branch.Family V} {E : Rat}

variable {q : Rat}

omit [DecidableEq V] in
theorem arrived {e : Edge V} (m : e ∈ moves x l) : e.2 ∈ l := by
  induction l generalizing x with
  | nil => contradiction
  | cons y l ih =>
    rw [moves] at m
    rcases List.mem_cons.mp m with rfl|v
    · exact .head _
    · exact .tail _ (ih v)

omit [DecidableEq V] in
theorem rooted.destination (r : rooted fixed need F) {e : Edge V} (m : e ∈ Branch.carried F) :
    e.2 ∈ need := by
  obtain ⟨v,h,k⟩ := List.mem_flatMap.mp m
  exact (r _ h).2 (arrived k)

theorem net_mean (e : rooted fixed need F) (nd : need.Nodup)
    (pos : 0 < via d x x need) (nn : 0 ≤ q) (hi : q ≤ 1) :
    let R := via d x x need
    let b := R*q
    Circle.Mean (Circle.stops d x need b) R
      (fun a => net d (Circle.window (Circle.turn d x need) a b) F) ((1-q)*familyCost d F) := by
  let R := via d x x need
  unfold familyCost
  rw [←sum_left]
  apply Circle.mean_sum (Branch.carried F) (v:=fun i a =>
    toBuy d (Circle.window (Circle.turn d x need) a (R*q)) i)
  intro i m
  have t := (Circle.marginal nd (e.destination m) pos nn hi).2
  apply (Circle.multiply_same t (fare d i)).congr
  intro y _ _
  unfold Circle.inclusion toBuy;split <;> grind

structure Divided (fixed need : List V) (pending : V → Bool) (F G : Branch.Family V) : Prop where
  early : rooted fixed need F
  late : rooted fixed need G
  all : ∀ x ∈ need, foundIn F x ∨ foundIn G x
  wait : ∀ x ∈ need, pending x=true → foundIn G x

variable {pending : V → Bool}

omit [DecidableEq V] in
theorem rooted.openJobs (e : rooted fixed need F) (f : foundIn F x) :
    ∃ p ∈ F, p.1 ∈ fixed ∧ x ∈ p.2 := by
  obtain ⟨p,t,m⟩ := f;exact ⟨p,t,(e _ t).1,m⟩

theorem Divided.test (e : Divided fixed need pending F G) (d : Space V)
    (prep : Excursion.Prepared pool need fixed marks o) :
    ∃ K, Excursion.test pool need fixed marks pending K ∧
      familyCost d K=net d marks F+familyCost d G := by
  obtain ⟨H,t,f,c⟩ := split_marks d marks e.early
  have ok : rooted (marks++fixed) need (H++G) := by
    intro p m;rcases List.mem_append.mp m with m|m
    · exact t _ m
    · exact ⟨List.mem_append_right _ (e.late _ m).1,(e.late _ m).2⟩
  refine ⟨H++G,⟨?_,?_,?_⟩,by rw [family_pair,c]⟩
  · intro y m
    have q := ok _ m
    exact ⟨(prep.requirements pending).first q.1,
      fun _ v => prep.site.mpr (.inl (q.2 v))⟩
  · intro y m
    rcases prep.site.mp m with n|v
    · rcases e.all y n with a|a
      · rcases f y a with z|z
        · exact .inl (List.mem_append_left _ z)
        · exact .inr (ok.openJobs (find_in_both.mpr (.inl z)))
      · exact .inr (ok.openJobs (find_in_both.mpr (.inr a)))
    · exact .inl (List.mem_append_right _ v)
  · intro y m
    rcases List.mem_append.mp m with z|z
    · obtain ⟨n,u⟩ := List.mem_filter.mp z
      obtain ⟨v,r,b,k⟩ := e.late.openJobs (e.wait _ n u)
      exact .inr ⟨_,List.mem_append_right _ r,b,k⟩
    · exact .inl z

end OnlineRTSP.Geo
