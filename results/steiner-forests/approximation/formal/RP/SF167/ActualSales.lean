import RP.SF167.MeasuredAuction
namespace Tempo.Joint
open QCode Finset R67
open scoped Classical
noncomputable section
variable {I J : Type} {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
open R67.Auction
variable {T X : I → Type} [∀ i,QCode (T i)] [∀ i,QCode (X i)] [∀ i,DecidableEq (T i)]
  {d : ∀ i,Desk (T i)} {b : ∀ i,Server (T i) (X i)}
  {v : ∀ i,Panel (d i)} {a : ∀ i,T i}
  {q : ∀ i,Trade (T i) (X i)} {z : ∀ i,Auction.Log (d i) (X i)}


namespace Accessible
variable (H : Accessible m x d b)
include H
theorem next (hz : Ready m x z) : Ready m x (fun i => Auction.change (d i) (b i) (z i)) := by
  have ht : Ready m x (fun i =>
      match consult (d i) (b i) (z i).2.1 with
      | some q => purchase (d i) (z i) q
      | none => Auction.advance (d i) (b i) (z i)) := by
    apply (H.order hz.proj2.proj1).byOption
    · exact fun r he => ((H.charge hz).via r).change fun i => by rw [he]
    exact fun r _ hq he => ((H.via r).buy (hz.via r) hq).change fun i => by rw [he]
  apply ((hz.proj1.natLt H.rounds.ready).ite ht hz).change
  intro i
  rw [Auction.change]
  cases consult (d i) (b i) (z i).2.1 <;> rfl

theorem space {c : I → Chart} (hc : Small (fun i => (m i).size (x i)) (fun i => (c i).bits)) :
    Capped m x (fun i (z : Auction.Log (d i) (X i)) =>
      recorded (c i) (m i) (d i) (b i) (d i).fuel z) := by
  have ht := H.fuel.small
  have hm : Small (fun i => (m i).size (x i)) (fun i => Auction.power (d i).fuel) :=
    ((Small.const _ trimLimit).mul ht).add (Small.const _ 1)
  have he : Capped m x (fun i => within (c i) (m i) (d i) (d i).fuel) :=
    Capped.table H.keys.members (Capped.covers hc hm)
  have hy := he.getSome (fun i => consult (d i) (b i)) (fun r _ ha _ => (H.via r).order ha)
  exact (Capped.nat ht).pair (he.pair (hy.list ht))

theorem run (hv : ∀ i,Visible (d i) (b i)) : Ready m x (fun i => (d i).sales (b i)) := by
  obtain ⟨c,hc,he⟩ := H.denoms
  have hz : Ready m x (fun i => Auction.first (d i) (X i)) :=
    (Ready.fixed m x (0:ℕ)).zip ((H.keys.members.table
      (CanCall.fixed m x (fun i => ↥(d i).keys) (0:ℚ))).zip
        (Ready.nil m x (fun i => Trade (T i) (X i))))
  have hq := (H.space hc).cycle (f:=fun i => Auction.change (d i) (b i)) H.fuel hz
    (fun i n hn => (Auction.controlled (b i) (he i) n).more hn)
    (fun r _ ht _ => (H.via r).next ht)
  exact hq.proj2.proj2.change fun i => Auction.orders (hv i)
end Accessible

end
end Tempo.Joint
