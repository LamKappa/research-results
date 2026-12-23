import Candidate.GroupPrices
namespace OnlineRTSP.Deterministic
open Batch

variable {I Route : Type} (u : GroupData I) (a : TwoPrices I)
def asProposal (y : Route) (l r : Rat) : Proposal Route :=
  ⟨y,l,r,vectorize u a.old,vectorize u a.reserve⟩

theorem prices_legal (b : Bounds u) (p : PriceCaps u a) (y : Route) (l r : Rat) :
    (asProposal u a y l r).Legal := by
  refine ⟨fun i => nonnegative p.held_nonneg (bag u i),
    fun i => nonnegative p.old_nonneg (bag u i),?_⟩
  change total (vectorize u a.old) ≤ 1
  rw [group_total u b,←b.normalized]
  exact sumOn_mono _ (fun i _ => by
      have h := b.shortened i
      have d := p.cap i
      grind)

def quoteAt (y : Proposal Route) (i : Index) := y.old i
def declaredAt (p : Launch) (v : Proposal Route) :=
  PlanId p v (activeCount u).val (canPromote u)

def Observation (p : Launch) (v : Proposal Route) (o : List Nat) (live : Point) :=
  let r := declaredAt u p v
  Reachable r.menu.ask o ∧
  (∀ i : Index, i.val < r.menu.ask → i.val ∉ o → v.old i = 2*p.remain i/3) ∧
  (∀ i, 0 ≤ live i ∧ live i ≤ v.old i)

theorem attached {p : Launch} {v : Proposal Route} {d : Rat} {o : List Nat} {live : Point}
    (mass : p.masses=vectorize u u.mu) (re : p.remain=vectorize u u.residual)
    (old : v.old = vectorize u a.old) (b : Bounds u) (cap : PriceCaps u a)
    (h : p.Legal) (k : v.Legal) (paid : Payable p v d) (obs : Observation u p v o live) :
    Readable (declaredAt u p v) o (atStatus p.B (current p v d))
      (actualPrices v live) (halves u a) := by
  rw [record_exact]
  obtain ⟨ul,absent,clamp⟩ := obs
  refine ⟨ul,h.2.2.1,⟨k.2.1,fun i => (clamp i).1,k.1⟩,paid.2.2.1,paid.2.1,?_,?_,
      fun i => (clamp i).2,?_⟩
  · intro i
    change v.old i ≤ 2*p.remain i/3
    rw [re,old];exact old_caps u a cap i
  · intro i watch miss
    change 2*p.remain i/3 ≤ v.old i
    rw [absent i watch miss];exact Rat.le_refl
  · intro i child
    exact by_child u a b cap mass re old i (named_child u child)

/-- The two child tests in this application always evaluate the costs of
    their own actual subgroup. Their sum alone cannot be supplied as input. -/
theorem decision_on_groups {p : Launch} {v : Proposal Route} {d : Rat}
    {o : List Nat} {live : Point} (numbers : entireD=true)
    (mass : p.masses=vectorize u u.mu) (re : p.remain=vectorize u u.residual)
    (old : v.old = vectorize u a.old) (b : Bounds u) (cap : PriceCaps u a)
    (small : p.x ≤ 45/100) (h : p.Legal) (k : v.Legal) (paid : Payable p v d)
    {lambda : Point} (cell : pickCell p.x p.masses = some (p.cell,lambda))
    (obs : Observation u p v o live) :
    ActionWitness (declaredAt u p v) o (atStatus p.B (current p v d)) (actualPrices v live)
      (halves u a) ∧
    ∀ i r, let selected := ids (side (bag u i) r)
           (halves u a).length i r = sumOn selected u.residual ∧
           (halves u a).loss i r = 3/2 * sumOn selected a.old ∧
           0 ≤ (halves u a).loss i r ∧ (halves u a).loss i r ≤ (halves u a).length i r := by
  have ord : Ordered p.masses := by rw [mass];exact pack_ordered b.mu_nonneg b.normalized
  have prices := attached u a mass re old b cap h k paid obs
  have same : declaredAt u p v = PlanId p v (active p.masses).val (canPromote u) := by
    rw [mass];rfl
  rw [same] at prices ⊢
  refine ⟨from_entire numbers small ord h k paid cell _ prices,?_⟩
  intro i r
  have x := side_limited u a b cap i r
  exact ⟨rfl,rfl,x.1,x.2.1⟩

end OnlineRTSP.Deterministic
