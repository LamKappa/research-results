import RP.Tempo.High
namespace Tempo.Source.Query
open QCode Finset R85 R85.Input R85.Orders
open Stack
noncomputable section

def complete (p : Query) := word p.market

theorem all_prices (m : Scale) : Ready m input market :=
  (given m).row (prior m)

theorem full_time :
    Resource (fun p : Query => p.count) (fun p => p.bits) input complete :=
  efficient all_prices

def Represents (p : Query) : Prop :=
  p.WellBilled ∧
    p.a.graph.serves (p.paid ∪ p.market.stop) ∧
    p.a.graph.bill p.market.stop ≤ 2*p.a.core.ordinaryY (order p.a.ID) p.paid ∧
    ∀ F,p.a.core.Minimal p.paid F →
      Nonempty (p.market.Ready p.a.core p.paid (p.a.core.ordinary (order p.a.ID) p.paid) F)

theorem proof_data (p : Query) (h : p.a.graph.possible) : p.Represents := by
  have hg := p.a.same_possible.mpr h
  have hv := Orders.valid hg (listed _)
  have ht := hv.pricing p.paid
  exact ⟨p.certified h,(p.a.same_serves _).mp ht.stop,ht.cap,hv.compare _⟩

theorem stand_alone :
    ∃ c : Cmd, ∃ k : ℕ, ∀ p : Query,
      Complete c (encode p.input) (encode p.complete)
        (min ((p.bits+2)^k) (((encode p.input).length+2)^k)) ∧
      (∀ L : Market p.a.ID p.a.Name, ∀ t,
        Complete c (encode p.input) (encode (word L)) t → L=p.market) ∧
      (p.a.graph.possible → p.Represents) := by
  obtain ⟨c,k,h⟩ := full_time.binary
  refine ⟨c,k,fun p => ⟨h p,?_,proof_data p⟩⟩
  intro L t ht
  exact QCode.sep (Bin.inj_wire (single_output ht (h p)))
end
end Tempo.Source.Query
