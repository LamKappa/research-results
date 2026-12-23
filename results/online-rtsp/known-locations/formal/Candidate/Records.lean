import Candidate.Leaves

/-! The vehicle's irreversible decisions are timestamped. A motion starting
    at t belongs to the prefix through t even while it is in flight. No idle
    instruction exposes the end of an unknown wait. -/
namespace OnlineRTSP
variable {n : Nat}

structure Record (α : Type) where
  atTime : Rat
  item : α
  deriving DecidableEq

inductive Act (n : Nat)
  | go (dest : Site n)
  | job (i : Fin n)
  deriving DecidableEq

abbrev Log (n : Nat) := List (Record (Act n))
abbrev Flights (n : Nat) := List (Record (Site n))

def through {α : Type} (t : Rat) : List (Record α) → List (Record α)
  | [] => []
  | x :: xs => if x.atTime ≤ t then x :: through t xs else []

def realize : Log n → Path n
  | [] => []
  | ⟨b,.go y⟩ :: xs => .wait b :: .move y :: realize xs
  | ⟨b,.job i⟩ :: xs => .wait b :: .serve i :: realize xs

def Good (d : Data n) (r : Calendar n) (w : Log n) : Prop :=
  Feasible d r (realize w)

def makespan (d : Data n) (w : Log n) := elapsed d (realize w)

def legs (x : Site n) : Log n → Flights n
  | [] => []
  | ⟨_,.job _⟩ :: xs => legs x xs
  | ⟨b,.go y⟩ :: xs => if x = y then legs y xs else ⟨b,y⟩ :: legs y xs


theorem legs_none_before {d : Data n} {r : Calendar n} {p : Pose n} {w : Log n}
    (h : ran d r p (realize w)) {t : Rat} (earlier : t < p.now) :
    through t (legs p.site w) = [] := by
  induction w generalizing p with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨b, y⟩
    cases y with
    | go z =>
      rw [realize,ran,ran] at h
      have h' : p.now ≤ b := h.1
      have l := d.nonneg p.site z
      have k : ¬b ≤ t := by grind
      have a := ih h.2.2 (by simp only [next];grind)
      change through t (legs z rest) = [] at a
      rw [legs]
      split
      · exact a
      · simp [through,k]
    | job i =>
      rw [realize,ran,ran] at h
      have h' : p.now ≤ b := h.1
      have a := d.work_nonneg i
      rw [legs]
      have m := ih h.2.2 (by simp only [next];grind)
      exact m

theorem legs_through {d : Data n} {r : Calendar n} {p : Pose n} {w : Log n}
    (h : ran d r p (realize w)) (t : Rat) :
    legs p.site (through t w) = through t (legs p.site w) := by
  induction w generalizing p with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨b, y⟩
    cases y with
    | go z =>
      rw [realize,ran,ran] at h
      rw [through,legs]
      by_cases l : b ≤ t
      · have k := ih h.2.2
        change legs z (through t rest) = through t (legs z rest) at k
        by_cases e : p.site=z <;> simp [l,e,legs,k,through]
      · have a := d.nonneg p.site z
        have k := legs_none_before h.2.2 (t:=t) (by simp only [next];grind)
        change through t (legs z rest) = [] at k
        by_cases e : p.site=z <;> simp [l,e,legs,k,through]
    | job i =>
      rw [realize,ran,ran] at h
      rw [through,legs]
      by_cases l : b ≤ t
      · simp only [l,ite_true,legs]
        have m := ih h.2.2
        exact m
      · have a := d.work_nonneg i
        simp only [l,ite_false,legs]
        exact (legs_none_before h.2.2 (t:=t) (by simp only [next];grind)).symm

def Journey (d : Data n) (x : Site n) (a c : Rat) : Flights n → Prop
  | [] => x = none ∧ a ≤ c
  | ⟨b,y⟩::ys => a ≤ b ∧ x ≠ y ∧ Journey d y (b + d.dist x y) c ys

def Opportunity (r : Calendar n) (i : Fin n) (x : Site n) : Flights n → Prop
  | [] => False
  | ⟨b,y⟩::ys => (x = some i ∧ r i ≤ b) ∨ Opportunity r i y ys

theorem journey_earlier {d : Data n} {x : Site n} {a a' c : Rat} {us : Flights n}
    (h : Journey d x a c us) (le : a' ≤ a) : Journey d x a' c us := by
  cases us with
  | nil => exact ⟨h.1, Rat.le_trans le h.2⟩
  | cons u us => exact ⟨Rat.le_trans le h.1,h.2⟩

theorem journey_of_log {d : Data n} {r : Calendar n} {p : Pose n} {w : Log n}
    (h : ran d r p (realize w)) (home : (arrive d p (realize w)).site = none) :
    Journey d p.site p.now (arrive d p (realize w)).now (legs p.site w) := by
  induction w generalizing p with
  | nil => exact ⟨home,by simp [realize]⟩
  | cons a rest ih =>
    rcases a with ⟨b,y⟩
    cases y with
    | go z =>
      rw [realize,ran,ran] at h
      have u : p.now ≤ b := h.1
      have j := ih h.2.2 home
      simp only [next] at j
      rw [legs];split
      · rename_i e
        rw [e]
        rw [e,d.diag,Rat.add_zero] at j
        simpa only [realize,arrive_cons,next,e,d.diag,Rat.add_zero] using journey_earlier j u
      · exact ⟨u,by assumption,j⟩
    | job i =>
      rw [realize,ran,ran] at h
      have u : p.now ≤ b := h.1
      have v := d.work_nonneg i
      rw [legs]
      exact journey_earlier (ih h.2.2 home) (by simp only [next];grind)

theorem hits_of_log {d : Data n} {r : Calendar n} {p : Pose n} {w : Log n} {i : Fin n}
    (h : ran d r p (realize w)) (home : (arrive d p (realize w)).site = none)
    (req : (p.site = some i ∧ r i ≤ p.now) ∨ i ∈ jobs (realize w)) :
    Opportunity r i p.site (legs p.site w) := by
  induction w generalizing p with
  | nil => simp [realize] at home; simp [home,realize,jobs] at req
  | cons a rest ih =>
    rcases a with ⟨b,y⟩
    cases y with
    | go z =>
      rw [realize,ran,ran] at h
      simp only [realize,jobs] at req
      have u : p.now ≤ b := h.1
      have v := d.nonneg p.site z
      rw [legs];split
      · rename_i e
        rw [e]
        exact ih h.2.2 home (by simp only [next];grind)
      · rw [Opportunity]
        rcases req with req|req
        · exact .inl ⟨req.1,Rat.le_trans req.2 u⟩
        · exact .inr (ih h.2.2 home (.inr req))
    | job j =>
      rw [realize,ran,ran] at h
      simp only [realize,jobs,List.mem_cons] at req
      have u : p.now ≤ b := h.1
      have v : p.site = some j ∧ r j ≤ b := h.2.1
      have p₁ := d.work_nonneg j
      rw [legs]
      have m := ih h.2.2 home (by simp only [next];grind)
      exact m

theorem good_flights {d : Data n} {r : Calendar n} {w : Log n} (h : Good d r w) :
    Journey d none 0 (makespan d w) (legs none w) ∧
    ∀ i, Opportunity r i none (legs none w) :=
  ⟨journey_of_log h.1 h.2.1,fun i => hits_of_log h.1 h.2.1 (.inr (h.2.2.cover i))⟩

end OnlineRTSP
