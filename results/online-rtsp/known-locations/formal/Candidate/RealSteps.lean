import Candidate.TimedRuns
namespace OnlineRTSP.Drive
open Network
variable {n : Nat} {d : Data n} {r r' : Calendar n} {x y : Site n}
    {t u v : Rat} {s : Script (Site n)}


def publish : Tick (Site n) → Record (Act n)
  | (t,some i,true) => ⟨t,.job i⟩
  | (t,none,true) => ⟨t,.go none⟩
  | (t,x,false) => ⟨t,.go x⟩

def issue (s : Script (Site n)) : Log n := s.map publish

theorem clean_go (t : Rat) (x : Site n) (s : Script (Site n)) :
    issue (go t x::s)=⟨t,.go x⟩::issue s := by cases x <;> rfl

theorem publish_time (b : Tick (Site n)) : (publish b).atTime=b.1 := by
  obtain ⟨t,y,c⟩ := b
  cases y <;> cases c <;> rfl

theorem cut_issue (t : Rat) (s : Script (Site n)) :
    through t (issue s)=issue (throughTime t s) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    unfold throughTime issue at *
    rw [List.map_cons,through,publish_time,List.takeWhile]
    by_cases z : a.1 ≤ t <;> simp [z,ih]

theorem observance (e : SameUntil r r' t) : See (Geo.reveal r) (Geo.reveal r') t := by
  intro x h le
  cases x with
  | none => exact Iff.rfl
  | some i =>
    have h := e.mono le i
    unfold Released at h
    simp only [Geo.reveal]
    split at h <;> split at h <;> grind

theorem known {f : (Site n → Rat) → Script (Site n)} (e : Online f) :
    Knows (fun r => issue (f (Geo.reveal r))) := by
  intro r r' _ _ t h
  rw [cut_issue,cut_issue,e _ _ _ (observance h)]

theorem skipped (s : Script (Site n)) : jobs (realize (issue s))=(done s).filterMap id := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    obtain ⟨t,x,c⟩ := a
    cases c
    · change jobs (realize (issue (go t x::s)))=_
      rw [clean_go];exact ih
    · cases x with
      | none => exact ih
      | some i => exact congrArg (List.cons i) ih

theorem Runs.actual (zero : ZeroWork d) (run : Runs (geometry d) (Geo.reveal r) x t s y u) :
    ran d r ⟨x,t⟩ (realize (issue s)) ∧
    (arrive d ⟨x,t⟩ (realize (issue s))).site=y ∧
    (arrive d ⟨x,t⟩ (realize (issue s))).now ≤ u := by
  induction s generalizing x t with
  | nil => exact ⟨trivial,run⟩
  | cons a s ih =>
    obtain ⟨b,z,c⟩ := a
    obtain ⟨earliest,atSite,rest⟩ := run
    cases c
    · have q := ih rest
      cases z <;> exact ⟨⟨earliest,trivial,q.1⟩,q.2⟩
    · obtain ⟨rfl,e⟩ := atSite rfl
      cases x with
      | none =>
        have advance : b+d.dist none none=b := by rw [d.diag,Rat.add_zero]
        have q' := ih (t:=b+d.dist none none) (x:=none) (by rw [advance];exact rest)
        exact ⟨⟨earliest,trivial,q'.1⟩,q'.2⟩
      | some i =>
        have advance : b+d.work i=b := by rw [zero,Rat.add_zero]
        have q' := ih (t:=b+d.work i) (x:=some i) (by rw [advance];exact rest)
        exact ⟨⟨earliest,⟨rfl,e⟩,q'.1⟩,q'.2⟩

theorem complete (zero : ZeroWork d) (run : Runs (geometry d) (Geo.reveal r) none 0 s none u)
    (full : (done s).Perm (sites n)) : Good d r (issue s) ∧ makespan d (issue s) ≤ u := by
  have ⟨a,b,c⟩ := run.actual zero
  have e := full.filterMap id
  rw [sites,List.filterMap_cons,List.filterMap_map] at e
  refine ⟨⟨a,b,?_⟩,c⟩
  rw [skipped];simpa [Full,Function.comp_def] using e

end OnlineRTSP.Drive
