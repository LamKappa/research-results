import Candidate.Aggregation

namespace OnlineRTSP
variable {n : Nat}

def countJobs (w : Log n) := (jobs (realize w)).length

/-- Stop an action log at the requested number of service starts. -/
def trim : Nat → Log n → Log n
  | 0, _ => []
  | _+1, [] => []
  | k+1, ⟨b,.go y⟩ :: xs => ⟨b,.go y⟩ :: trim (k+1) xs
  | k+1, ⟨b,.job i⟩ :: xs => ⟨b,.job i⟩ :: trim k xs

theorem count_good {d : Data n} {r : Calendar n} {w : Log n}
    (h : Good d r w) : countJobs w = n :=
  h.2.2.length_eq.trans List.length_finRange

theorem trim_prefix (k : Nat) (w : Log n) : ∃ t, w = trim k w ++ t := by
  induction w generalizing k with
  | nil => cases k <;> exact ⟨[],rfl⟩
  | cons e es ih =>
    cases k with
    | zero => exact ⟨_,rfl⟩
    | succ k =>
      rcases e with ⟨b,a⟩
      cases a with
      | go y => obtain ⟨t,h⟩ := ih (k+1);exact ⟨t,congrArg (List.cons _) h⟩
      | job i => obtain ⟨t,h⟩ := ih k;exact ⟨t,congrArg (List.cons _) h⟩

theorem trim_jobs (w : Log n) {k : Nat} (h : countJobs w ≤ k) :
    jobs (realize (trim k w)) = jobs (realize w) := by
  induction w generalizing k with
  | nil => cases k <;> rfl
  | cons e es ih =>
    cases k with
    | zero =>
      have hempty := List.eq_nil_of_length_eq_zero (show (jobs (realize (e::es))).length = 0 from Nat.eq_zero_of_le_zero h)
      exact hempty.symm
    | succ k =>
      rcases e with ⟨b,a⟩
      cases a with
      | go y => exact ih h
      | job i =>
        simp only [countJobs,realize,jobs,List.length_cons] at h
        exact congrArg (List.cons i) (ih (Nat.le_of_succ_le_succ h))

theorem trim_stays {k : Nat} (w u : Log n) (le : k ≤ countJobs w) :
    trim k (w++u) = trim k w := by
  induction w generalizing k with
  | nil =>
    have eq : k=0 := Nat.eq_zero_of_le_zero le
    subst k; simp [trim]
  | cons e es ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rcases e with ⟨b,a⟩
      cases a with
      | go y => exact congrArg (List.cons _) (ih le)
      | job i => exact congrArg (List.cons _) (ih (Nat.le_of_succ_le_succ le))

theorem trim_through (w : Log n) (k : Nat) (t : Rat) :
    through t (trim k w) = trim k (through t w) := by
  induction w generalizing k with
  | nil => cases k <;> rfl
  | cons e es ih =>
    cases k with
    | zero => simp [trim,through]
    | succ k =>
      rcases e with ⟨b,a⟩
      cases a <;> by_cases y : b ≤ t <;> simp [trim,through,y,ih]

theorem through_decomp {α : Type} (w : List (Record α)) (t : Rat) :
    ∃ u, w = through t w ++ u := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    rw [through]
    split
    · obtain ⟨u,v⟩ := ih; exact ⟨u,congrArg (List.cons _) v⟩
    · exact ⟨_,rfl⟩

theorem ran_time {d : Data n} {r : Calendar n} {p : Pose n} {xs : Path n}
    (h : ran d r p xs) : p.now ≤ (arrive d p xs).now := by
  have a := ran_lower h
  have b := d.nonneg p.site (arrive d p xs).site
  grind

theorem through_all {d : Data n} {r : Calendar n} {p : Pose n} {w : Log n}
    (ok : ran d r p (realize w)) {t : Rat} (le : (arrive d p (realize w)).now ≤ t) :
    through t w = w := by
  induction w generalizing p with
  | nil => rfl
  | cons e es ih =>
    rcases e with ⟨b,a⟩
    cases a with
    | go y =>
      rw [realize,ran,ran] at ok
      have h := ih ok.2.2 le
      have lt := Rat.le_trans (ran_time (p:=next d p (.wait b)) (r:=r)
        (xs:= _ :: realize es) ok.2) le
      change b ≤ t at lt
      simp only [through,lt,ite_true,h]
    | job i =>
      rw [realize,ran,ran] at ok
      have h := ih ok.2.2 le
      have lt := Rat.le_trans (ran_time (p:=next d p (.wait b)) (r:=r)
        (xs:= _ :: realize es) ok.2) le
      change b ≤ t at lt
      simp only [through,lt,ite_true,h]

def shortened (d : Data n) (w : Log n) : Log n :=
  trim n w ++ [⟨makespan d (trim n w), .go none⟩]

theorem shortened_spec {d : Data n} {r : Calendar n} {w : Log n} (h : Good d r w) :
    Good d r (shortened d w) ∧ makespan d (shortened d w) ≤ makespan d w := by
  obtain ⟨t,eq⟩ := trim_prefix n w
  have key := trim_jobs w (Nat.le_of_eq (count_good h))
  have H := h.1
  have Hhome := h.2.1
  rw [eq,realize_append,ran_append] at H
  rw [eq,realize_append,arrive_append] at Hhome
  let p := arrive d (start n) (realize (trim n w))
  have bound := ran_lower H.2
  rw [Hhome] at bound
  have l : p.now + d.dist p.site none ≤ makespan d w := by
    unfold makespan elapsed
    conv => rhs;rw [eq,realize_append,arrive_append]
    exact bound
  have full := h.2.2
  rw [←key] at full
  have s : makespan d (trim n w) = p.now := rfl
  have goal : shortened d w = trim n w ++ [⟨p.now,.go none⟩] := rfl
  rw [goal]
  unfold Good Feasible
  simp only [realize_append,ran_append,arrive_append,jobs_append,realize,jobs,
             List.append_nil,ran,allowed,arrive_cons,arrive_nil,next]
  refine ⟨⟨⟨H.1,Rat.le_refl,trivial,trivial⟩,trivial,full⟩,?_⟩
  unfold makespan elapsed
  rw [realize_append,arrive_append]
  exact l

theorem trim_agree {d : Data n} {r : Calendar n} {w v : Log n} {t : Rat}
    (ok : Good d r w) (eq : through t w = through t v)
    (le : makespan d (trim n w) ≤ t) : trim n v = trim n w := by
  obtain ⟨q,f⟩ := trim_prefix n w
  have use := ok.1
  rw [f,realize_append,ran_append] at use
  have a : through t (trim n w) = trim n w := through_all use.1 le
  rw [trim_through,eq] at a
  obtain ⟨b,hb⟩ := through_decomp v t
  have len : n ≤ countJobs (trim n (through t v)) := by
    rw [a]
    unfold countJobs
    rw [trim_jobs _ (Nat.le_of_eq (count_good ok))]
    exact Nat.le_of_eq (count_good ok).symm
  have ls : countJobs (trim n (through t v)) ≤ countJobs (through t v) := by
    obtain ⟨l,m⟩ := trim_prefix n (through t v)
    unfold countJobs
    conv => rhs;rw [m,realize_append,jobs_append,List.length_append]
    omega
  rw [←a]
  conv => lhs;rw [hb]
  exact trim_stays _ _ (Nat.le_trans len ls)

end OnlineRTSP
