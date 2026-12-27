import Candidate.Offline2087.WholeFlow

namespace Offline2087.Offer.Flow
open OnlineRTSP OnlineRTSP.Network Price
variable {V A W : Type} [DecidableEq V]

def bill (f : Flow V) (d : Space V) (b : Board V A) (outer : V → Bool) :=
  b.total f.vs d f.r outer
def output (f : Flow V) (d : Space V) (b : Board V A) (outer : V → Bool) (w : Walks V) :=
  b.kept (b.retain f.vs d f.r outer w)
def finalPairs (f : Flow V) (d : Space V) (b : Board V A) (outer : V → Bool) (w : Walks V) :=
  minimumPairs f.vs f.vs f.r d (f.output d b outer w)

variable {f : Flow V} {d : Space V} {tree : Graph V}

theorem Data.performance (h : f.Data) (full : ∀ v, v ∈ f.vs) (metric : f.w=fare d)
    (ports : Covers f.ports [f.r] tree)
    {b : Board V A} (valid : b.Sound) (vertices : b.root=f.port) (columns : b.endpoints=f.Y)
    (outer : V → Bool) {w : Walks V}
    (quota : w.Meets (fun v => values (b.endpoints v)) (b.issueList f.vs d f.r outer)) :
    let G := f.output d b outer w
    let J := f.finalPairs d b outer w
    Pairing G J ∧ parity (G++J) f.r f.r ∧
    sumOn (G++J) (fare d) ≤ 1/2-Tail.U+sumOn tree (fare d)+f.bill d b outer := by
  have base : Payment.Base b.root f.fullFund tree f.r := by
    rw [vertices];exact h.facility full ports
  have late (j) (k : j<3) : Payment.Residue b.root
      (fun v => values (b.endpoints v) j) (f.later j) := by
    rw [vertices,columns];exact h.residue full j k
  have cap : Payment.price d f.fullFund ≤ 1 := by
    rw [fullFund,Payment.issue_price,←metric];exact h.full_pay
  have cost (j) (k : j<3) : Payment.price d (f.later j) ≤ 1-time j := by
    rw [later,Payment.issue_price,←metric];exact h.later_pay j k
  exact Board.fulfilled valid full h.clean base f.later late cap (cost 0 (by decide))
    (cost 1 (by decide)) (cost 2 (by decide)) quota h.clean (fun _ _ => ⟨full _,full _⟩)

/-- A single minimizing row is chosen *before* the three quota calls. -/
def chosen (f : Flow V) (d : Space V) (μ : Mix W) (start : W)
    (b : W → Board V A) (outer : W → V → Bool) :=
  μ.pick (fun x => f.bill d (b x) (outer x)) start

theorem Data.minimum_height (h : f.Data) (full : ∀ v, v ∈ f.vs)
    (metric : f.w=fare d) (ports : Covers f.ports [f.r] tree)
    (shrink : f.h ≤ f.M+1/2)
    {μ : Mix W} {start : W} (seed : start ∈ μ.rows)
    {b : W → Board V A} {outer : W → V → Bool}
    (valid : ∀ x ∈ μ.rows, (b x).Sound ∧ (b x).root=f.port ∧ (b x).endpoints=f.Y)
    {l r : Slot → Edge V → Event W}
    (support : f.Joint μ (fun x => f.bill d (b x) (outer x)) l r) :
    let t := f.chosen d μ start b outer
    t ∈ μ.rows ∧ ∀ w : Walks V,
    w.Meets (fun v => values ((b t).endpoints v)) ((b t).issueList f.vs d f.r (outer t)) →
      let G := f.output d (b t) (outer t) w
      let J := f.finalPairs d (b t) (outer t) w
      Pairing G J ∧ parity (G++J) f.r f.r ∧
      sumOn (G++J) (fare d) ≤ Tail.cap+sumOn tree (fare d) := by
  let t := f.chosen d μ start b outer
  have sel : t ∈ μ.rows ∧ f.bill d (b t) (outer t) ≤ f.phaseCap := h.actual support seed
  refine ⟨sel.1,?_⟩
  intro w quota
  obtain ⟨s,p,c⟩ := valid _ sel.1
  obtain ⟨q,k,e⟩ := h.performance full metric ports s p c _ quota
  exact ⟨q,k,h.height shrink h.cheap (Rat.le_trans e (Rat.add_le_add_left.mpr sel.2))⟩

end Offline2087.Offer.Flow
