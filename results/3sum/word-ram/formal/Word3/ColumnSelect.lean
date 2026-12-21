import Word3.ColumnOrdinal

/-!
Locate a job by its ordinal. The branch list and degree of each branch
are compile-time constants, while lengths depend on the runtime digit count.
-/
namespace Word3.Columns
open Word3.Zero

variable {D d K t : ℕ}

def stages (kind : Channel) (J : ℕ) :=
  (List.range (J+1)).map fun j => (kind,j)

def scanOrder (K : ℕ) :=
  stages .unit (2*K) ++ (stages .count K ++ stages .signed K)

def jobs (D : ℕ) (xs : List (Channel × ℕ)) :=
  xs.flatMap fun s => atDegree D s.1 s.2

theorem schedule_eq (D K : ℕ) : schedule D K = jobs D (scanOrder K) := by
  simp only [schedule,segment,scanOrder,jobs,stages,List.flatMap_append,
    List.flatMap_map]

def select (f : ℤ → Fin 6 → ℤ) (b val D : ℕ) (w : Channel → ℤ) :
    List (Channel × ℕ) → ℕ → ℤ
  | [], _ => 0
  | (kind,j)::xs, t =>
      if t < (6*D)^j then w kind * coeff f b val D j t
      else select f b val D w xs (t-(6*D)^j)

def item (f : ℤ → Fin 6 → ℤ) (b off : ℕ) (a : ℤ) (w : Channel → ℤ)
    (job : Job (d+1)) := w job.kind * factor f (Cell.src d b off a) job.index

theorem select_jobs (f : ℤ → Fin 6 → ℤ) (b off d : ℕ) (a : ℤ) (w : Channel → ℤ)
    (xs : List (Channel × ℕ)) (ht : t < (jobs (d+1) xs).length) :
    select f b (Carry.shifted off a) (d+1) w xs t =
      item f b off a w (jobs (d+1) xs)[t] := by
  induction xs generalizing t with
  | nil => simp [jobs] at ht
  | cons z xs ih =>
    obtain ⟨kind,j⟩ := z
    have hlen : (atDegree (d+1) kind j).length = (6*(d+1))^j := by
      rw [atDegree,List.length_map,terms_length]
    have hh : jobs (d+1) ((kind,j)::xs) = atDegree (d+1) kind j ++ jobs (d+1) xs := rfl
    simp only [hh] at ht ⊢
    rw [select]
    split
    · rename_i h
      rw [List.getElem_append_left (by rwa [hlen])]
      simp only [atDegree,List.getElem_map]
      rw [coeff_eq f b off d a (z:=t) (j:=j) (by rwa [terms_length])]
      rfl
    · rename_i h
      rw [List.getElem_append_right (by rw [hlen];omega)]
      rw [List.length_append,hlen] at ht
      simpa only [hlen] using ih (t:=t-(6*(d+1))^j) (by omega)

theorem select_eq (f : ℤ → Fin 6 → ℤ) (b off d : ℕ) (a : ℤ) (w : Channel → ℤ)
    (ht : t < (schedule (d+1) K).length) :
    select f b (Carry.shifted off a) (d+1) w (scanOrder K) t =
      item f b off a w (schedule (d+1) K)[t] := by
  simp only [schedule_eq] at ht ⊢
  exact select_jobs f b off d a w _ ht

theorem select_left (x : Instance) (b off d : ℕ) (a : ℤ)
    (ht : t < (schedule (d+1) K).length) :
    select xTerm b (Carry.shifted off a) (d+1) (fun k => weight x.A x.f k a) (scanOrder K) t =
      left x b off (schedule (d+1) K)[t] a :=
  select_eq _ b off d a _ ht

theorem select_right (x : Instance) (b off d : ℕ) (a : ℤ)
    (ht : t < (schedule (d+1) K).length) :
    select yTerm b (Carry.shifted off a) (d+1) (fun k => weight x.B x.g k a) (scanOrder K) t =
      right x b off (schedule (d+1) K)[t] a :=
  select_eq _ b off d a _ ht

end Word3.Columns
