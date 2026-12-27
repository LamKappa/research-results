import Candidate.NormalForm

namespace OnlineRTSP
variable {n : Nat} {α : Type}

theorem through_skip_tail (t : Rat) (xs ys : List (Record α))
    (e : through t ys = []) : through t (xs++ys) = through t xs := by
  induction xs with
  | nil => exact e
  | cons a as ih => simp [through,ih]

theorem through_done (t : Rat) {xs : List (Record α)} (ys : List (Record α))
    (h : through t xs = xs) :
    through t (xs++ys) = xs++through t ys := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    by_cases ht : a.atTime ≤ t
    · simp [through,ht] at h
      simp [through,ht,ih h]
    · simp [through,ht] at h

def Stops (d : Data n) (f : Calendar n → Log n) : Prop :=
  ∀ r s, Valid r → Valid s → ∀ t, SameUntil r s t →
    makespan d (f r) ≤ t → f s = f r

theorem eq_shortened {d : Data n} {r : Calendar n} {w v : Log n} {t : Rat}
    (h : Good d r w) (eq : through t w = through t v)
    (le : makespan d (trim n w) ≤ t) :
    shortened d v = shortened d w := by
  unfold shortened
  rw [trim_agree h eq le]

theorem shortened_knows {d : Data n} {f : Calendar n → Log n}
    (hf : Knows f) (ok : ∀ r, Valid r → Good d r (f r)) :
    Knows fun r => shortened d (f r) := by
  intro r s vr vs t same
  dsimp only
  have h := hf r s vr vs t same
  by_cases l : makespan d (trim n (f r)) ≤ t
  · rw [eq_shortened (ok r vr) h l]
  by_cases k : makespan d (trim n (f s)) ≤ t
  · rw [eq_shortened (ok s vs) h.symm k]
  unfold shortened
  rw [through_skip_tail _ _ _ (by simp [through,l]),
      through_skip_tail t (trim n (f s)) _ (by simp [through,k]),
      trim_through,trim_through,h]

theorem shortened_stops {d : Data n} {f : Calendar n → Log n}
    (hf : Knows f) (ok : ∀ r, Valid r → Good d r (f r)) :
    Stops d fun r => shortened d (f r) := by
  intro r s vr vs t same le
  apply eq_shortened (ok r vr) (hf r s vr vs t same)
  apply Rat.le_trans _ le
  let p := arrive d (start n) (realize (trim n (f r)))
  change p.now ≤ makespan d (shortened d (f r))
  unfold shortened makespan elapsed
  rw [realize_append,arrive_append]
  change p.now ≤ p.now + d.dist p.site none
  have := d.nonneg p.site none
  grind

theorem log_finish_lower {d : Data n} {r : Calendar n} {w : Log n}
    (h : Good d r w) : OPT d r ≤ makespan d w := OPT_le h

def asLog (d : Data n) (p : Pose n) : Path n → Log n
  | [] => []
  | .wait u::xs => asLog d ⟨p.site,u⟩ xs
  | .move y::xs => ⟨p.now,.go y⟩ :: asLog d (next d p (.move y)) xs
  | .serve i::xs => ⟨p.now,.job i⟩ :: asLog d (next d p (.serve i)) xs

/-- Directly serving an order always returns with a final move. -/
theorem direct_log (d : Data n) (r : Calendar n) (x : Site n) (t : Rat)
    (xs : List (Fin n)) :
    let w := realize (asLog d ⟨x,t⟩ (direct d r x t xs))
    ran d r ⟨x,t⟩ w ∧ jobs w = xs ∧
    arrive d ⟨x,t⟩ w = ⟨none,finish d r x t xs⟩ := by
  induction xs generalizing x t with
  | nil => simp [direct,realize,asLog,ran,next,allowed,jobs,finish]
  | cons i is ih =>
    have h := ih (some i) (max (t+d.dist x (some i)) (r i)+d.work i)
    simp only [direct,asLog,ran,realize,allowed,next,jobs,finish,arrive_cons]
    exact ⟨⟨Rat.le_refl,trivial,by grind,⟨trivial,by grind⟩,h.1⟩,
      congrArg (List.cons i) h.2.1,h.2.2⟩

theorem best_log (d : Data n) (r : Calendar n) :
    ∃ w, Good d r w ∧ makespan d w = OPT d r := by
  let xs := optimumOrder d r
  refine ⟨asLog d (start n) (direct d r none 0 xs),?_⟩
  obtain ⟨legal,eq,atEnd⟩ := direct_log d r none 0 xs
  unfold Good Feasible makespan elapsed start
  rw [eq,atEnd]
  exact ⟨⟨legal,rfl,optimum_full ..⟩,rfl⟩

end OnlineRTSP
