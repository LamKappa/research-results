import Candidate.Dispatch.Offline

/-! A real-time cut reads only arrivals already seen. In particular, the
dispatches at t are determined *after* all the arrivals at t. -/
noncomputable section
namespace OBP.Dispatch

def before (t : ℝ) (s : Schedule) : Schedule := s.filter (fun b => decide (b.time < t))
def sent (t : ℝ) (s : Schedule) : Schedule := s.filter (fun b => decide (b.time ≤ t))
def live (t : ℝ) (s : Schedule) : Schedule := s.filter (fun b => decide (t ≤ b.time))
def seen (t : ℝ) (xs : List Item) : List Item := xs.filter (fun x => decide (x.a ≤ t))

variable {η t : ℝ} {s r : Schedule} {x : Item} {xs : List Item}

theorem Persists.fixed_past (f : Persists t s r) (test : Trip → Bool)
    (past : ∀ z, test z = true → z.time < t) : s.filter test = r.filter test := by
  induction f with
  | more q h =>
    symm
    simp only [List.filter_nil]
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    exact fun ht => (past a ht).not_ge (h a ha)
  | @keep b c p q _ fixed _ ih =>
    by_cases hb : test b = true
    · obtain rfl := fixed (.inl (past b hb))
      simp [hb,ih]
    by_cases hc : test c = true
    · exact (hb ((fixed (.inr (past c hc))).symm ▸ hc)).elim
    simp [hb,hc,ih]

theorem Persists.departed (f : Persists t s r) : before t s = before t r :=
  f.fixed_past _ (fun _ h => of_decide_eq_true h)

theorem Persists.earlier (f : Persists t s r) {u : ℝ} (hu : u < t) :
    sent u s = sent u r :=
  f.fixed_past _ (fun _ h => lt_of_le_of_lt (of_decide_eq_true h) hu)

theorem live_iff {b : Trip} : b ∈ live t s ↔ b ∈ s ∧ t ≤ b.time := by
  simp [live]

theorem tied {b : Trip} (h : b ∈ s) (e : b.time = t) :
    b ∈ live t s ∧ b ∉ before t s := by
  simp [live_iff,before,h,e]

theorem Rule.replay (A : Rule η) (t : ℝ) (h : Param.Input η xs) :
    ∃ k : Param.Input η (seen t xs), sent t (A.plan xs h) = sent t (A.plan (seen t xs) k) := by
  induction xs with
  | nil => exact ⟨h,rfl⟩
  | cons y ys ih =>
    by_cases hy : y.a ≤ t
    · have eq : seen t (y :: ys) = y :: ys := by
        apply List.filter_eq_self.mpr
        intro z hz
        apply decide_eq_true
        rcases List.mem_cons.mp hz with rfl|hz
        · exact hy
        · exact (h.1.2.1 z hz).trans hy
      generalize seen t (y::ys) = zs at eq ⊢
      subst zs
      exact ⟨h,rfl⟩
    · have eq : seen t (y :: ys) = seen t ys := by simp [seen,hy]
      obtain ⟨k,hk⟩ := ih (prior h)
      rw [eq]
      exact ⟨k,((A.causal y ys h).earlier (lt_of_not_ge hy)).symm.trans hk⟩

/-- Future extensions, including the choice of horizon, cannot change
any dispatch through a cut with the same visible arrivals. -/
theorem Rule.nonanticipation (A : Rule η) {ys} (hx : Param.Input η xs)
    (hy : Param.Input η ys) (eq : seen t xs = seen t ys) :
    sent t (A.plan xs hx) = sent t (A.plan ys hy) := by
  obtain ⟨a,ha⟩ := A.replay t hx
  obtain ⟨b,hb⟩ := A.replay t hy
  generalize seen t xs = u at a ha eq
  generalize seen t ys = v at b hb eq
  subst u
  exact ha.trans hb.symm

theorem Rule.offline (A : Rule η) (h : Param.Input η xs) :
    Achievable xs (A.count xs h) := by
  have hc := A.valid xs h
  exact ⟨_, rfl, hc.loaded h.1, fun b hb => (hc.2 b hb).1⟩

theorem Rule.cost_floor (A : Rule η) (h : Param.Input η xs) :
    optimum xs ≤ A.count xs h := (optimum_spec h.1).2 _ (A.offline h)

end OBP.Dispatch
