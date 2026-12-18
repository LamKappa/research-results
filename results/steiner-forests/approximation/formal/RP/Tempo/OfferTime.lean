import RP.Tempo.Resource
namespace Tempo.Source.Query
open QCode Finset R85 R85.Input R85.Orders
open Stack
noncomputable section

def market (p : Query) := row p.a.core (order p.a.ID) p.paid
def data (p : Query) := bookData p.market
def output (p : Query) := word p.data

/-- The ordered physical columns, all claimed and witness masks and
all masses at any supplied prior purchase. The stopping forest is
intentionally projected out of this theorem. -/
theorem build (m : Scale) : Ready m input data :=
  (given m).bids (prior m)

theorem billable :
    Resource (fun p : Query => p.count) (fun p => p.bits) input output :=
  efficient build

theorem identify : Function.Injective (fun p : Query => encode p.input) :=
  fun _ _ h => same (Bin.inj_wire h)

def WellBilled (p : Query) : Prop :=
  p.market.count ≤ Net.orderBound p.a.Point p.a.ID ∧
  (∀ i,Bid.certified p.a.core p.paid (p.market.bid i)) ∧
  (∀ σ,p.market.v σ ≤ 1) ∧
  R85.p*p.market.C p.a.core ≤ R85.J * p.a.core.ordinaryY (order p.a.ID) p.paid

theorem certified (p : Query) (h : p.a.graph.possible) : p.WellBilled := by
  have hg := p.a.same_possible.mpr h
  have hb := (Orders.valid hg (listed _)).pricing p.paid
  exact ⟨Orders.size hg (listed _) p.paid,hb.cert,hb.total,hb.settled⟩

theorem full_record :
    ∃ c : Cmd, ∃ k : ℕ, ∀ p : Query,
      Complete c (encode p.input) (encode p.output)
        (min ((p.bits+2)^k) (((encode p.input).length+2)^k)) ∧
      (∀ L : List (Bid p.a.ID p.a.Name) × List ℚ, ∀ t,
        Complete c (encode p.input) (encode (word L)) t → L=p.data) ∧
      (p.a.graph.possible → p.WellBilled) := by
  obtain ⟨c,k,h⟩ := billable.binary
  refine ⟨c,k,fun p => ⟨h p,?_,certified p⟩⟩
  intro L t ht
  exact QCode.sep (Bin.inj_wire (single_output ht (h p)))

end
end Tempo.Source.Query
