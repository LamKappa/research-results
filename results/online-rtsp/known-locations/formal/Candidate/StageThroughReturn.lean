import Candidate.FirstComputer
namespace OnlineRTSP.Bit.PrefixInput
open Stack Network Deterministic Geo
variable {J : Nat}

def Finished (p : StartCase J) (r : Calendar p.n) :=
  p.nextOffer r=none ∧ Good p.data r (Drive.issue (p.segment r)) ∧
    makespan p.data (Drive.issue (p.segment r)) ≤ 219/100*OPT p.data r

def Unfinished (p : StartCase J) (r : Calendar p.n) :=
  let q := p.atBase r
  let script := Drive.issue (p.segment r)
  let final := arrive p.data (OnlineRTSP.start p.n) (realize script)
  ran p.data r (OnlineRTSP.start p.n) (realize script) ∧ final.site=none ∧ final.now ≤ (p.trip r).1 ∧
  (Drive.done (p.segment r)).Nodup ∧ jobs (realize script)=(Drive.done (p.segment r)).filterMap id ∧
  p.nextOffer r=some q.result ∧ q.Guarantee

structure DoneThroughReturn (p : StartCase J) : Prop where
  causal : Knows (fun r => Drive.issue (p.segment r))
  consistent : ∀ r r' t, SameUntil r r' t → (p.trip r).1 ≤ t →
    p.trip r=p.trip r' ∧ p.rest r=p.rest r' ∧ p.nextOffer r=p.nextOffer r'
  atReturn : ∀ r, if p.ready r then Finished p r else Unfinished p r

theorem proof_at (p : StartCase J) : DoneThroughReturn p := by
  refine ⟨p.knows,?_,?_⟩
  · intro r r' t seen back
    obtain ⟨a,b⟩ := p.history seen back
    exact ⟨a,b,p.same_delivery seen back⟩
  · intro r;split
    · rename_i yes
      refine ⟨?_,p.closed r yes⟩
      unfold StartCase.nextOffer;rw [ite_eq_left yes]
    · rename_i no
      have u := Bool.eq_false_iff.mpr no
      have de : p.segment r=(p.trip r).2.1 := by simp [StartCase.segment,u]
      have g : p.nextOffer r=some (p.atBase r).result := ite_eq_right no
      have v := Bit.Arrival.sound _ (p.next_ready r u)
      obtain ⟨a,b,c⟩ := (p.actual r).actual.valid.actual p.free
      unfold Unfinished
      dsimp only
      rw [de]
      exact ⟨a,b,c,(p.actual r).actual.distinct,Drive.skipped _,g,v⟩

/-- A complete-calendar evaluator for the causal first phase. The event driver
    uses redacted calendar entries when simulating a prefix. -/
theorem verified (J : Nat) :
    ∃ (vm : Machine) (q : Poly), (∀ v : PrefixInput J, ∃ k,
      vm.Sends (pack v.source) k (pack (encode v.output)) ∧ k ≤ q.atN (pack v.source).length) ∧
      ∀ p : StartCase J, DoneThroughReturn p := by
  obtain ⟨vm,q,r⟩ := (code J).machine
  exact ⟨vm,q,r,proof_at⟩

end OnlineRTSP.Bit.PrefixInput
