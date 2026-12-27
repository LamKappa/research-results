import Candidate.Machines
namespace OnlineRTSP
variable {n : Nat} {d : Data n} {r : Calendar n}

def Timely : Rat → Log n → Prop
  | _, [] => True
  | t, a::l => t ≤ a.atTime ∧ Timely a.atTime l

theorem Timely.mono {w : Log n} {x y : Rat} (h : Timely y w) (k : x ≤ y) : Timely x w := by
  cases w with
  | nil => trivial
  | cons a l => exact ⟨Rat.le_trans k h.1,h.2⟩

theorem Timely.starts {w : Log n} {t : Rat} (h : Timely t w) :
    ∀ a ∈ w, t ≤ a.atTime := by
  induction w generalizing t with
  | nil => simp
  | cons a l ih =>
    intro b m
    rcases List.mem_cons.mp m with rfl|m
    · exact h.1
    · exact Rat.le_trans h.1 (ih h.2 b m)

theorem Timely.remaining {w : Log n} {s : Rat} (h : Timely s w) (t : Rat) :
    Timely t (later t w) := by
  induction w generalizing s with
  | nil => trivial
  | cons e es ih =>
    by_cases a : e.atTime < t
    · simpa [later,List.dropWhile,a] using ih h.2
    · have k : t ≤ e.atTime := by grind
      simp only [later,List.dropWhile,a]
      exact ⟨k,h.2⟩

theorem Timely.splice {plan cont : Log n} {t u : Rat} (h : Timely t plan) (le : t ≤ u)
    (k : Timely u cont) : Timely t (before u plan ++ cont) := by
  induction plan generalizing t with
  | nil => exact k.mono le
  | cons e es ih =>
    by_cases a : e.atTime < u
    · simp only [before,List.takeWhile,a]
      exact ⟨h.1,ih h.2 (Rat.le_of_lt a)⟩
    · simpa [before,List.takeWhile,a] using k.mono le

theorem Timely.window {w : Log n} {t u : Rat} (h : Timely t w) :
    ∀ e ∈ before u w, t ≤ e.atTime ∧ e.atTime < u := by
  induction w generalizing t with
  | nil => simp [before]
  | cons a l ih =>
    by_cases eq : a.atTime < u
    · intro e m
      simp [before,List.takeWhile,eq] at m
      rcases m with rfl|m
      · exact ⟨h.1,eq⟩
      · obtain ⟨x,y⟩ := ih h.2 e m
        exact ⟨Rat.le_trans h.1 x,y⟩
    · simp [before,List.takeWhile,eq]

theorem physical_order {p : Pose n} {w : Log n} (h : ran d r p (realize w)) :
    Timely p.now w := by
  induction w generalizing p with
  | nil => trivial
  | cons a l ih =>
    rcases a with ⟨t,act⟩
    cases act with
    | go y =>
      rw [realize,ran,ran] at h
      have a := d.nonneg p.site y
      exact ⟨h.1,(ih h.2.2).mono (by simp only [next];grind)⟩
    | job i =>
      rw [realize,ran,ran] at h
      have a := d.work_nonneg i
      exact ⟨h.1,(ih h.2.2).mono (by simp only [next];grind)⟩

theorem Good.timely {w : Log n} (h : Good d r w) (t : Rat) :
    Timely t (later t w) := (physical_order h.1).remaining t

theorem preview_timely {k : Nat} {p : Policy k} (sound : SoundOn d (p d))
    (s : Seed k) (r : Calendar n) (valid : Valid r) {t : Rat} (ht : 0 ≤ t) :
    Timely t (preview (p d s) t (Released r t)) :=
  (sound.2 s _ (dummy_valid valid ht)).timely _

/-- The old channel admitted a timestamp-zero departure in the final
    time-two buffer. The trip is feasible as a list of timestamps, but
    this specific buffer cannot be sent at t = 2 under the repaired rule. -/
def backdated : Log 1 := [⟨0,.go (some 0)⟩,⟨2,.job 0⟩,⟨2,.go none⟩]

theorem reject_backdate : Timely 0 backdated ∧ ¬ Timely 2 backdated := by
  simp only [backdated,Timely]
  grind

end OnlineRTSP
