import Candidate.Obligations

namespace OnlineRTSP
variable {n : Nat}

def visit (d : Data n) (r : Calendar n) (x : Site n) (t b : Rat)
    (i : Site n) (y : Site n) : Log n :=
  let leg := ⟨depart d r x t b i, Act.go y⟩
  match i with
  | none => [leg]
  | some j => [⟨max t (r j), .job j⟩,leg]

def transfer (d : Data n) (r : Calendar n) (x : Site n) (t : Rat) (u : Owed n) :
    Flights n → Log n
  | [] => []
  | ⟨b,y⟩::ys =>
    let i := admit r u x b
    visit d r x t b i y ++ transfer d r y (depart d r x t b i + d.dist x y) (debit u i) ys

def project (d : Data n) (r : Calendar n) (w : Log n) : Log n :=
  transfer d r none 0 (List.finRange n) (legs none w)

theorem realize_append (xs ys : Log n) :
    realize (xs ++ ys) = realize xs ++ realize ys := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨b,x⟩
    cases x <;> simp [realize,ih]

theorem admission_at {r : Calendar n} {u : Owed n} {x : Site n} {b : Rat} {j : Fin n}
    (h : admit r u x b = some j) : x = some j ∧ j ∈ u ∧ r j ≤ b := by
  cases x <;> simp only [admit] at h <;> grind

theorem visit_step (d : Data n) (r : Calendar n) (x : Site n) (t b : Rat)
    (u : Owed n) (y : Site n) :
    let i := admit r u x b
    let seq := realize (visit d r x t b i y)
    ran d r ⟨x,t⟩ seq ∧
      arrive d ⟨x,t⟩ seq = ⟨y,depart d r x t b i + d.dist x y⟩ ∧
      (jobs seq ++ debit u i).Perm u := by
  dsimp only
  cases h : admit r u x b with
  | none =>
    simp only [visit,realize,ran,next,allowed,jobs,arrive_cons,arrive_nil,debit,List.nil_append]
    exact ⟨⟨by simp only [depart,readyToLeave];grind,trivial,trivial⟩,trivial,List.Perm.refl _⟩
  | some j =>
    obtain ⟨eq,mem,_⟩ := admission_at h
    subst x
    simp only [visit,realize,ran,next,allowed,jobs,arrive_cons,arrive_nil,debit,
      List.cons_append,List.nil_append]
    refine ⟨?_,trivial,(List.perm_cons_erase mem).symm⟩
    simp only [depart,readyToLeave]
    grind

theorem transfer_aux (d : Data n) (r : Calendar n)
    {x : Site n} {a c t : Rat} {u g : Owed n} {us : Flights n}
    (j : Journey (shadow d) x a c us)
    (hit : ∀ i ∈ g, Opportunity (shifted d r) i x us)
    (nu : u.Nodup) (ng : g.Nodup) (su : u ⊆ g)
    (lag : t + half d x + load d u ≤ a + load d g) :
    let xs := realize (transfer d r x t u us)
    ran d r ⟨x,t⟩ xs ∧ (arrive d ⟨x,t⟩ xs).site = none ∧
      (jobs xs).Perm u ∧ (arrive d ⟨x,t⟩ xs).now ≤ c := by
  induction us generalizing x a t u g with
  | nil =>
    obtain ⟨hx,hta⟩ := j
    have g0 : g=[] := by
      cases g with
      | nil => rfl
      | cons i is => exact (hit i (List.mem_cons_self ..)).elim
    have u0 : u=[] := by
      subst g
      cases u with
      | nil => rfl
      | cons i is => exact False.elim (List.not_mem_nil (a := i) (su (List.mem_cons_self ..)))
    subst x u g
    simp only [half,load] at lag
    exact ⟨trivial,rfl,List.Perm.refl [],by change t ≤ c;grind⟩
  | cons e es ih =>
    rcases e with ⟨b,y⟩
    obtain ⟨tim,ne,tail⟩ := j
    have l := departure_bound d r nu ng su x tim lag
    have nxt := ih (t:=depart d r x t b (admit r u x b) + d.dist x y)
      tail (debit_next ng hit) (debit_nodup nu _) (debit_nodup ng _)
      (debit_sub d r x b nu ng su)
      (by rw [shadow_step d ne];grind)
    obtain ⟨legal,toEnd,perm,upper⟩ := nxt
    obtain ⟨head,step,removed⟩ := visit_step d r x t b u y
    simp only [transfer,realize_append,ran_append,arrive_append,step,jobs_append]
    exact ⟨⟨head,legal⟩,toEnd,(perm.append_left _).trans removed,upper⟩

theorem project_spec {d : Data n} {r : Calendar n} {w : Log n}
    (h : Good (shadow d) (shifted d r) w) :
    Good d r (project d r w) ∧ makespan d (project d r w) ≤ makespan (shadow d) w := by
  obtain ⟨j,hits⟩ := good_flights h
  obtain ⟨a,b,c,e⟩ := transfer_aux d r (t:=0) j
    (fun i _ => hits i) (List.nodup_finRange n) (List.nodup_finRange n)
    (List.Subset.refl _) (by simp only [half];grind)
  exact ⟨⟨a,b,c⟩,e⟩

theorem project_length (d : Data n) (r : Calendar n) (w : Log n) :
    (project d r w).length ≤ 2*w.length := by
  have bound : ∀ (x : Site n) (t : Rat) (u : Owed n) (us : Flights n),
      (transfer d r x t u us).length ≤ 2*us.length := by
    intro x t u us
    induction us generalizing x t u with
    | nil => simp [transfer]
    | cons a us ih =>
      rcases a with ⟨b,y⟩
      have h := ih y (depart d r x t b (admit r u x b)+d.dist x y)
                    (debit u (admit r u x b))
      have m : (visit d r x t b (admit r u x b) y).length ≤ 2 := by
        unfold visit; split <;> simp
      simp only [transfer,List.length_append,List.length_cons]
      omega
  have len : ∀ x : Site n, (legs x w).length ≤ w.length := by
    intro x
    induction w generalizing x with
    | nil => simp [legs]
    | cons e es ih =>
      rcases e with ⟨b,a⟩
      cases a with
      | go y => have := ih y; rw [legs];split <;> simp only [List.length_cons] <;> omega
      | job i => simp only [legs,List.length_cons];have := ih x;omega
  have h := bound none 0 (List.finRange n) (legs none w)
  have := len none
  unfold project;omega

end OnlineRTSP
