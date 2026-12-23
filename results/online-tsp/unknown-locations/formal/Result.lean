import Wire
namespace UnknownLocations.Cost
open OnlineRTSP (Machine Poly)
open OnlineRTSP.Bit
variable {ρ : Rat} {f : Solver} {A : List Job}

-- An update sends a single well-framed command, with deterministic time and
-- content. Nothing may be supplied in unread auxiliary storage.
theorem unique_response {vm : Machine} {x : OnlineRTSP.Bits} {a b : Frame} {t u : Nat}
    (ha : vm.Sends x t (bytes a)) (hb : vm.Sends x u (bytes b)) :
    t = u ∧ a = b := by
  obtain ⟨eq,w⟩ := ha.unique hb
  exact ⟨eq,unique w⟩

-- Cost includes every update, including superseded alarms. Bound command
-- traffic separately to expose all timestamps and label restoration costs.
theorem posted_size {vm : Machine} {frame : Frame} {q : Queue} {c : Nat}
    (run : WireRun vm A frame q c) :
    width (quiet q) ≤ c ∧ width frame ≤ c := by
  induction run with
  | nil =>
    change width ([] : List Panel) ≤ width vacant ∧ _
    exact ⟨by unfold vacant; rw [width_pair,width_nil];omega,Nat.le_refl _⟩
  | @step a x old nextFrame q cost k _ sends _ _ ih =>
    have wo : width nextFrame ≤ k := sends.writes
    have newCost : width nextFrame.2.2 + 1 ≤ width nextFrame := by
      rcases nextFrame with ⟨u,v,w⟩
      simp only [width_pair];omega
    have hist : width q.underway ≤ width (quiet q) :=
      sub_width (List.sublist_append_left ..)
    have acc : width (roll q nextFrame.2.1 nextFrame.2.2).underway ≤ cost := by
      unfold roll
      split
      · exact ih.1
      · exact Nat.le_trans hist ih.1
    have z := width_append (roll q nextFrame.2.1 nextFrame.2.2).underway [nextFrame.2.2]
    rw [width_cons,width_nil] at z
    change width ((roll q nextFrame.2.1 nextFrame.2.2).underway ++ [nextFrame.2.2]) ≤ _ ∧ _
    unfold wireCharge
    omega

def Certified (vm : Machine) (q : Poly) (ρ : Rat) (f : Solver) (A : List Job) :=
  let plan := stateQ ρ f A
  let actions := quiet plan
  let endTime := (policy ρ f A).quiet.home
  (∃ c, WireRun vm A (retained ρ f A) plan c ∧
         width actions ≤ c ∧ c ≤ q.atN (inputBits A)) ∧
  Executed (actions.map Prod.fst) endTime ∧
  ((actions.flatMap (fun v => v.2.1)).map UnknownLocations.Visit.job).Perm A ∧
  (∀ v ∈ actions, v.2.2 = v.1.finish ∧ v.2.1 = v.1.records) ∧
  endTime ≤ (1+ρ)*OPT A ∧
  (∀ B t, (∀ x ∈ B, t < x.time) →
      dispatch t actions = dispatch t (quiet (stateQ ρ f (A++B)))) ∧
  (∀ B t, Calendar (A++B) → (∀ x ∈ B, t < x.time) →
      byTime t ((quiet (stateQ ρ f (A++B))).map Prod.fst) =
      byTime t (actions.map Prod.fst))

theorem general_transfer (p : 1 ≤ ρ) (ok : Plain ρ f) (h : Standalone f) :
    ∃ vm q, ∀ A, Calendar A → Certified vm q ρ f A := by
  obtain ⟨vm,q,go⟩ := wired p ok (wrap ok h)
  refine ⟨vm,q,?_⟩
  intro a m
  obtain ⟨c,run,bd⟩ := go a m
  obtain ⟨feas,perm,_,cost,_⟩ := online_transfer p ok m
  obtain ⟨fs,log,panels⟩ := session_read a ρ f
  refine ⟨⟨c,run,(posted_size run).1,bd⟩,?_,?_,panels,cost,fun b t h => visible_queue a b ρ f t h,?_⟩
  · rw [fs]; exact feas
  · rw [log]; exact perm
  · intro b t mb later
    rw [(session_read (a++b) ρ f).1,fs]
    unfold policy
    rw [cached,cached]
    exact from_static_causal p ok m mb later

theorem main :
    Plain (3/2) Static.solve ∧ Standalone Static.solve ∧
    ∃ vm q, ∀ A, Calendar A →
      Certified vm q (3/2) Static.solve A ∧
      2*(unknownTSP A).quiet.home ≤ 5*OPT A := by
  have h := unwrapped baseline_program
  obtain ⟨vm,q,go⟩ := general_transfer (by grind) Static.plain h
  exact ⟨Static.plain,h,vm,q,fun _ m => ⟨go _ m,(five_halves_unconditional m).2.2.2.1⟩⟩

#print axioms unique_response
#print axioms posted_size
#print axioms general_transfer
#print axioms main
end UnknownLocations.Cost
