import Candidate.Records

/-! At a departure, a real job may already be done while the shadow still
    owes a visit. Carry the sum of the half durations for precisely that gap. -/
namespace OnlineRTSP
variable {n : Nat}
abbrev Owed (n : Nat) := List (Fin n)

def load (d : Data n) : Owed n → Rat
  | [] => 0
  | i::is => half d (some i) + load d is

theorem load_nonneg (d : Data n) (xs : Owed n) : 0 ≤ load d xs := by
  induction xs with
  | nil => rw [load];grind
  | cons i is ih => rw [load]; have := half_nonneg d (some i);grind

theorem load_erase (d : Data n) {i : Fin n} {xs : Owed n} (h : i ∈ xs) :
    load d xs = half d (some i) + load d (xs.erase i) := by
  induction xs with
  | nil => contradiction
  | cons j js ih =>
    by_cases e : j=i
    · subst j;simp [load]
    · have m : i ∈ js := by grind
      have z := ih m
      simp only [List.erase_cons,beq_iff_eq,e,ite_false,load]
      grind

theorem load_sub (d : Data n) {u v : Owed n} (nd : u.Nodup) (sub : u ⊆ v) :
    load d u ≤ load d v := by
  induction u generalizing v with
  | nil => exact load_nonneg d v
  | cons i is ih =>
    have h : i ∈ v := sub (List.mem_cons_self ..)
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have w := ih nd (v:=v.erase i) (by
      intro j hj
      have ne : j ≠ i := by grind
      exact (List.mem_erase_of_ne ne).mpr (sub (.tail _ hj)))
    rw [load, load_erase d h]
    grind

def admit (r : Calendar n) (u : Owed n) (x : Site n) (b : Rat) : Option (Fin n) :=
  match x with
  | none => none
  | some i => if i ∈ u ∧ r i ≤ b then some i else none

def debit (u : Owed n) : Option (Fin n) → Owed n
  | none => u
  | some i => u.erase i

theorem refreshed (r : Calendar n) (u : Owed n) (x : Site n) (b : Rat)
    (nd : u.Nodup) (j : Fin n) :
    j ∈ debit u (admit r u x b) ↔ j ∈ u ∧ ¬ (x = some j ∧ r j ≤ b) := by
  cases x with
  | none => simp [admit,debit]
  | some i =>
    simp only [admit]
    split
    · rw [debit,nd.mem_erase_iff];grind
    · rw [debit];grind

theorem debit_nodup {u : Owed n} (h : u.Nodup) (x : Site n) : (debit u x).Nodup := by
  cases x with
  | none => exact h
  | some i => exact h.erase i

theorem debit_sub (d : Data n) (r : Calendar n) (x : Site n) (b : Rat)
    {u g : Owed n} (nu : u.Nodup) (ng : g.Nodup) (su : u ⊆ g) :
    debit u (admit r u x b) ⊆ debit g (admit (shifted d r) g x b) := by
  intro j hj
  rw [refreshed r _ _ _ nu] at hj
  rw [refreshed _ _ _ _ ng]
  have := half_nonneg d (some j)
  exact ⟨su hj.1,by unfold shifted;grind⟩

theorem debit_next {r : Calendar n} {g : Owed n} (ng : g.Nodup)
    {x y : Site n} {b : Rat} {us : Flights n}
    (hh : ∀ i ∈ g, Opportunity r i x (⟨b,y⟩::us)) :
    ∀ i ∈ debit g (admit r g x b), Opportunity r i y us := by
  intro i hi
  rw [refreshed _ _ _ _ ng] at hi
  exact (hh i hi.1).resolve_left hi.2

def readyToLeave (d : Data n) (r : Calendar n) (t : Rat) : Site n → Rat
  | none => t
  | some i => max t (r i) + d.work i

def depart (d : Data n) (r : Calendar n) (x : Site n) (t b : Rat) (i : Site n) : Rat :=
  max (b + half d x) (readyToLeave d r t i)

theorem departure_bound (d : Data n) (r : Calendar n)
    {u g : Owed n} (nu : u.Nodup) (ng : g.Nodup) (su : u ⊆ g)
    (x : Site n) {a b t : Rat} (tim : a ≤ b)
    (lag : t + half d x + load d u ≤ a + load d g) :
    depart d r x t b (admit r u x b) + load d (debit u (admit r u x b)) ≤
      b + half d x + load d (debit g (admit (shifted d r) g x b)) := by
  have before := load_sub d nu su
  have after := load_sub d (debit_nodup nu _) (debit_sub d r x b nu ng su)
  cases x with
  | none =>
    simp only [admit,debit,depart,readyToLeave,half] at *
    grind
  | some i =>
    have nn := half_nonneg d (some i)
    have hh := half_twice d i
    have s : i ∈ u → i ∈ g := fun w => su w
    simp only [admit,shifted] at after ⊢
    by_cases real : i ∈ u ∧ r i ≤ b
    · have ee := load_erase d real.1
      by_cases ghost : i ∈ g ∧ r i + half d (some i) ≤ b
      · have ff := load_erase d ghost.1
        simp only [real,ghost,ite_true,debit,depart,readyToLeave,and_self] at after ⊢
        grind
      · simp only [real,ghost,ite_true,ite_false,debit,depart,readyToLeave,and_self] at after ⊢
        grind
    · by_cases ghost : i ∈ g ∧ r i + half d (some i) ≤ b
      · have ff := load_erase d ghost.1
        simp only [real,ghost,ite_true,ite_false,debit,depart,readyToLeave,and_self] at after ⊢
        grind
      · simp only [real,ghost,ite_false,debit,depart,readyToLeave] at after ⊢
        grind

end OnlineRTSP
