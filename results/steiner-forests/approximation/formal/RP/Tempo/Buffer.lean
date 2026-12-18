import RP.Tempo.Workshop
namespace Tempo
open QCode Finset Rates Rates.Desk Auction
variable {I J : Type} {T B : I → Type} [∀ i,QCode (T i)] [∀ i,QCode (B i)]
    [∀ i,DecidableEq (T i)] {m : Scale}
    {x : I → Word} {j : J → I} {y : J → Word}
    {d : ∀ i,Desk (T i)} {b : ∀ i,Server (T i) (B i)}
    {s v : ∀ i,T i → ℚ} {l : ∀ i,List (T i × ℚ)}
    {w : ∀ i,Trade (T i) (B i)} {h : ∀ i,Buffer (T i) (B i)}
    {c : I → Chart}

namespace AuctionTime
variable (e : AuctionTime m x d b)
include e


theorem increase (hh : Ready m x h) :
    Ready m x (fun i => Auction.raise (d i) (b i) (h i)) := by
  have he := hh.buffer
  have hv := e.raiseRate he.proj2.proj1
  refine (he.proj1.addNat (Ready.fixed _ _ 1)).newBuffer
    (e.keys.serial.priceList ?_) he.proj2.proj2
  intro J j y r a ha
  exact (Ready.fixed m y Rates.J).ratMin
    ((he.proj2.proj1.readPrices r a ha).add ((e.unit.via r).mul (hv r a ha)))

theorem decrease (hh : Ready m x h) (hw : Ready m x w) :
    Ready m x (fun i => Auction.buy (d i) (h i) (w i)) := by
  have he := hh.buffer
  refine he.proj1.newBuffer (e.keys.serial.priceList ?_) (hw.cons he.proj2.proj2)
  intro J j y r a ha
  have ht := he.proj2.proj1.readPrices r a ha
  exact (ha.setMem (hw.offerFields.proj2.proj1.via r)).ite (ht.subRat (e.unit.via r)) ht

theorem next (hh : Ready m x h) :
    Ready m x (fun i => Auction.change (d i) (b i) (h i)) := by
  have hu : Ready m x (fun i =>
      match response (d i) (b i) (h i).tab with
      | none => Auction.raise (d i) (b i) (h i)
      | some w => Auction.buy (d i) (h i) w) := by
    apply (e.answer hh.buffer.proj2.proj1).byOption
    · exact fun r he => ((e.increase hh).via r).change fun i => by rw [he]
    exact fun r _ hw he => ((e.via r).decrease (hh.via r) hw).change fun i => by rw [he]
  have hv := (e.rounds.ready.natLe hh.buffer.proj1).neg.iff fun _ => not_le
  exact (hv.ite hu hh).change fun i => by
    rw [by_case]
    cases response (d i) (b i) (h i).tab <;> rfl

theorem fits (hc : Small (fun i => m.size (x i)) (fun i => (c i).bits)) :
    Capped m x (fun i (h : Buffer (T i) (B i)) => Stocked (c i) m (d i) (b i) (d i).fuel h) := by
  let z := fun i => (c i).grow (d i).fuel
  have he : Small (fun i => m.size (x i)) (fun i => (z i).bits) :=
    hc.add ((Small.const _ 2).mul e.fuel.small)
  have hr : Capped m x (fun i (v : ℚ) => (c i).covers m (d i).fuel v) := by
    apply (Capped.chart he).shrink
    intro i v hv
    have hu : ((c i).grow 0).covers m (d i).fuel v := by
      simpa only [Chart.grow,Chart.covers,pow_zero,mul_one,mul_zero,add_zero] using hv
    exact hu.exportTo (Nat.zero_add _).le
  have ht : Capped m x (fun i => InTable (c i) m (d i) (d i).fuel) :=
    ((Capped.items e.keys).pair hr).list e.size.small
  have ha : Capped m x (fun i => CanBuy (c i) m (d i) (b i) (d i).fuel) :=
    ht.getSome _ fun r _ hl _ => (e.via r).answer hl
  apply ((Capped.nat e.fuel.small).pair (ht.pair (ha.list e.fuel.small))).ofCode
    (f:=fun i b => (b.seen,b.tab,b.bought))
  · exact fun _ _ => rfl
  exact fun _ _ h => h

theorem run :
    Ready m x (fun i => (d i).fast (b i) (d i).keys.serial) := by
  obtain ⟨c,hc,hd⟩ := e.denoms
  have h₀ : Ready m x (fun i => init (T i) (B i)) :=
    (Ready.fixed m x (0:ℕ)).newBuffer (Ready.nil ..) (Ready.nil ..)
  have hp := (e.fits hc).cycle (f:=fun i => Auction.change (d i) (b i)) e.fuel h₀
    (fun i n hn => (stocked (hd i) (b i) n).extend hn)
    (fun r _ he _ => (e.via r).next he)
  exact hp.buffer.proj2.proj2.change fun i => by rw [by_count];rfl
end AuctionTime
end Tempo
