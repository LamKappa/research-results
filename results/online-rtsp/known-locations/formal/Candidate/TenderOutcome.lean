import Candidate.TrialBound
namespace OnlineRTSP.Bit.Tender
open Stack Network Deterministic Geo

variable {K : Rat} {k : Nat} {d : Data k} {se : List (Ball (Site k))}
    {s t : Stage (Site k)} {done line : List (Site k)} {r : Calendar k} {time : Rat} {A : Launch}
    {left : Site k → List (Site k)} {table : Site k → Nat → Rat}

def prepare (h : Geometry (geometry d) (sites k) none se s t K)
    (unit : totalPrice (geometry d) (sites k) se t=1)
    (short : Shortened (geometry d) (sites k) se t
      (survivors (sites k) none (Geo.project (geometry d) se t none) done) left)
    (A : Launch) (r : Calendar k) (time : Rat) (table : Site k → Nat → Rat) : Tender :=
  ⟨k,d,se,t,done,A,reveal r,time,left,table,h.assembly.data,
    notice_trusted h all_sites unit short (reveal r) time table⟩

theorem seen_equal {r' : Calendar k}
    (h : Geometry (geometry d) (sites k) none se s t K)
    (unit : totalPrice (geometry d) (sites k) se t=1)
    (short : Shortened (geometry d) (sites k) se t
      (survivors (sites k) none (Geo.project (geometry d) se t none) done) left)
    (same : ∀ z, time<r z ↔ time<r' z) (A : Launch) (table : Site k → Nat → Rat) :
    (prepare h unit short A r time table).readings =
      (prepare h unit short A r' time table).readings := by
  have eq : (fun z => decide (time<reveal r z))=(fun z => decide (time<reveal r' z)) := by
    funext z;cases z with
    | none => rfl
    | some a => rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq];exact same a
  unfold readings prepare
  dsimp only;rw [eq]

def Result (v : Tender) (C K : Rat) (nn : 0 ≤ K) :=
  let rack := current (geometry v.data) (sites v.n) v.se v.coarse none v.done v.r v.time v.left v.bills
  let z := response K nn v
  ServesPoints (geometry v.data) (sites v.n) v.se v.coarse none v.r v.time v.done v.launch rack C z.1 ∧
  0 ≤ z.2 ∧ z.2 ≤ Geo.delta C v.launch.x+100*errorLimit C

def Span (p : Tender) (s : Stage (Site p.n)) (line : List (Site p.n)) (r : Calendar p.n)
    (K : Rat) :=
  let D := geometry p.data
  let pool := sites p.n
  let v := timetable p.data r
  let A := p.launch
  p.r=reveal r ∧ Geometry D pool none p.se s p.coarse K ∧
  0 ≤ p.time ∧ (∃ x ∈ pool, p.time < p.r x) ∧ (∀ x ∈ p.done, p.r x ≤ p.time) ∧
  Shortened D pool p.se p.coarse
    (survivors pool none (Geo.project D p.se p.coarse none) p.done) p.left ∧
  TrialBound D pool p.se s p.coarse none
    (survivors pool none (Geo.project D p.se p.coarse none) p.done) v p.time p.left p.bills ∧
  Near D (backbone D pool p.se p.coarse none) none line ∧
  totalPrice D pool p.se p.coarse=1 ∧ via D none none line ≤ 45/100 ∧ A.Legal ∧
  A.x=via D none none line ∧ p.time=trigger A ∧ 0 ≤ A.a ∧ A.a ≤ 1/5 ∧ A.length ≤ A.x-A.y ∧
  FirstTour A (Geo.delta (OPT p.data r) A.x) (errorLimit (OPT p.data r))
    (overrun (outward D p.se p.coarse none v) A.x)

theorem outcome {p : Tender} {s : Stage (Site p.n)} {line : List (Site p.n)}
    {r : Calendar p.n} (nn : 0 ≤ K) (e : Span p s line r K) : Result p (OPT p.data r) K nn := by
  obtain ⟨re,h,z,w,c,u,f,b,g,sl,j,v,y,l,a,t,p1⟩ := e
  have clock := dated_opt p.data r
  rw [←re] at clock
  exact h.issue all_sites clock z w c u f b g sl nn j v y l a t p1

theorem verified (K : Rat) (nn : 0 ≤ K) :
    ∃ (vm : Machine) (q : Poly), ∀ p : Tender,
      (∃ cost, vm.Sends (pack p.src) cost (pack (encode (response K nn p))) ∧
        cost ≤ q.atN (pack p.src).length) ∧
      ∀ s line r, Span p s line r K → Result p (OPT p.data r) K nn := by
  obtain ⟨vm,q,r⟩ := compiled K nn
  exact ⟨vm,q,fun p => ⟨r p,fun _ _ _ h => outcome nn h⟩⟩
end OnlineRTSP.Bit.Tender
