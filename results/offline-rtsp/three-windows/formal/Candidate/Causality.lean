import Candidate.Projection

namespace OnlineRTSP
variable {n : Nat}

/-- All departures and service starts at the cutoff belong to the public history.
    The final part of a wait carries no message about future notifications. -/
def Causal (play : Calendar n → Log n) : Prop :=
  ∀ r r' t, SameUntil r r' t → through t (play r) = through t (play r')

def ongoing (r : Calendar n) (h : Rat) (u : Owed n) (x : Site n) (t : Rat) : Log n :=
  match x with
  | none => []
  | some i => if i ∈ u ∧ r i ≤ h ∧ t ≤ h then [⟨max t (r i), .job i⟩] else []

theorem ongoing_eq {r s : Calendar n} {h : Rat} (e : SameUntil r s h)
    (u : Owed n) (x : Site n) (t : Rat) :
    ongoing r h u x t = ongoing s h u x t := by
  cases x with
  | none => rfl
  | some i =>
    specialize e i
    simp only [Released,ongoing] at *
    grind

theorem late_departure (d : Data n) (r : Calendar n) (x : Site n) (t : Rat)
    (u : Owed n) {b h : Rat} (unseen : ¬ b ≤ h) (y : Site n) (tail : Log n) :
    through h (visit d r x t b (admit r u x b) y ++ tail) = ongoing r h u x t := by
  have after : ∀ v, ¬depart d r x t b v ≤ h := by
    intro v
    have := half_nonneg d x
    unfold depart;grind
  cases x with
  | none => simp [ongoing,visit,admit,through,after]
  | some i =>
    by_cases g : i ∈ u ∧ r i ≤ b
    · simp only [admit,g,and_self,ite_true,visit,List.cons_append,List.nil_append,
                 through,after,ite_false,ongoing]
      grind
    · simp only [admit,g,ite_false,visit,List.cons_append,List.nil_append,
                 through,after,ongoing]
      grind

theorem admit_eq {r s : Calendar n} {b : Rat} (e : SameUntil r s b)
    (u : Owed n) (x : Site n) : admit r u x b = admit s u x b := by
  cases x with
  | none => rfl
  | some i => specialize e i; simp only [admit,Released] at *;grind

theorem SameUntil.value {r s : Calendar n} {t : Rat}
    (e : SameUntil r s t) {i : Fin n} (h : r i ≤ t) : r i = s i := by
  specialize e i
  simp only [Released] at *
  grind

theorem known_visit (d : Data n) {r s : Calendar n} {b : Rat}
    (e : SameUntil r s b) (u : Owed n) (x y : Site n) (t : Rat) :
    depart d r x t b (admit r u x b) = depart d s x t b (admit s u x b) ∧
    visit d r x t b (admit r u x b) y = visit d s x t b (admit s u x b) y := by
  rw [← admit_eq e u x]
  cases j : admit r u x b with
  | none => exact ⟨rfl,rfl⟩
  | some i =>
    have a := SameUntil.value e (admission_at j).2.2
    simp [visit,depart,readyToLeave,a]

theorem through_append {α : Type} (h : Rat) (head : List (Record α))
    {xs ys : List (Record α)} (eq : through h xs = through h ys) :
    through h (head ++ xs) = through h (head ++ ys) := by
  induction head with
  | nil => exact eq
  | cons a as ih => simp [through,ih]

theorem transfer_prefix (d : Data n) {r s : Calendar n} {h : Rat} (hr : SameUntil r s h)
    (u : Owed n) (x : Site n) (t : Rat) {v w : Flights n} {a c a' c' : Rat}
    (hv : Journey (shadow d) x a c v)
    (hw : Journey (shadow d) x a' c' w)
    (obs : through h v = through h w) :
    through h (transfer d r x t u v) = through h (transfer d s x t u w) := by
  induction v generalizing x t u w a a' with
  | nil =>
    have home : x = none := hv.1
    cases w with
    | nil => rfl
    | cons f fs =>
      rcases f with ⟨b,y⟩
      have no : ¬b ≤ h := by
        intro l
        simp [through,l] at obs
      simp only [transfer]
      rw [late_departure d s x t u no,home]
      rfl
  | cons f fs ih =>
    rcases f with ⟨b,y⟩
    cases w with
    | nil =>
      have home : x = none := hw.1
      have no : ¬ b ≤ h := by intro l;simp [through,l] at obs
      simp only [transfer]
      rw [late_departure d r x t u no,home];rfl
    | cons g gs =>
      rcases g with ⟨k,z⟩
      by_cases l : b ≤ h
      · have m : k ≤ h := by by_cases hn : k ≤ h;exact hn;simp [through,l,hn] at obs
        simp only [through,l,m,ite_true,List.cons.injEq,Record.mk.injEq] at obs
        rcases obs with ⟨⟨rfl,rfl⟩,rest⟩
        have cut := hr.mono l
        obtain ⟨dt,body⟩ := known_visit d cut u x y t
        simp only [transfer]
        rw [body,dt,admit_eq cut]
        exact through_append _ _ (ih _ _ _ hv.2.2 hw.2.2 rest)
      · have m : ¬k ≤ h := by intro v;simp [through,l,v] at obs
        simp only [transfer]
        rw [late_departure d r x t u l,
          late_departure d s x t u m,ongoing_eq hr]

theorem project_causal (d : Data n) (g : Calendar n → Log n)
    (ok : ∀ r, Good (shadow d) (shifted d r) (g (shifted d r)))
    (h : Causal g) : Causal (fun r => project d r (g (shifted d r))) := by
  intro r s t same
  have a := (ok r).1
  have b := (ok s).1
  have eq := h _ _ _ (shift_causal d same)
  have w := congrArg (legs (none : Site n)) eq
  change legs (start n).site (through t (g (shifted d r))) = legs (start n).site (through t (g (shifted d s))) at w
  rw [legs_through a,legs_through b] at w
  exact transfer_prefix d same _ _ _ (good_flights (ok r)).1 (good_flights (ok s)).1 w

end OnlineRTSP
