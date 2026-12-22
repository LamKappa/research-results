import RP.SF167.SaleTime
import RP.SF167.RecordSize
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


omit [(i : I) → DecidableEq (T i)] in
theorem Ready.orderFields (hq : Ready m x q) :
    Ready m x fun i => ((q i).actual,(q i).names,(q i).cost) := hq

structure Accessible (m : I → Scale) (x : I → Word) (d : ∀ i,Desk (T i))
    (b : ∀ i,Server (T i) (X i)) : Prop where
  keys : Ready m x (fun i => (d i).keys)
  priority : CanCall m x (fun i => (d i).priority)
  test : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
    ∀ s : ∀ i,T (j i) → ℚ,CanCall (m ∘ j) y s →
    Ready (m ∘ j) y fun i => (b (j i)).test (s i)
  level : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
    ∀ s : ∀ i,T (j i) → ℚ,CanCall (m ∘ j) y s →
    CanCall (m ∘ j) y fun i => (b (j i)).level (s i)

namespace Accessible
variable (H : Accessible m x d b)
include H
omit [(i : I) → DecidableEq (T i)] in
theorem via (r : Refines m x y j) :
    Accessible (m ∘ j) y (fun i => d (j i)) (fun i => b (j i)) :=
  ⟨H.keys.via r,H.priority.via r,fun t => H.test (r.comp t),fun t => H.level (r.comp t)⟩

omit [(i : I) → DecidableEq (T i)] in
theorem rounds : Meter m x fun i => (d i).rounds :=
  (Meter.fixed m x budget).mul H.keys.amount
omit [(i : I) → DecidableEq (T i)] in
theorem fuel : Meter m x fun i => (d i).fuel :=
  (((Meter.fixed m x 2).mul H.keys.amount).add (Meter.fixed m x 1)).mul H.rounds
omit [(i : I) → DecidableEq (T i)] in
theorem unit : Ready m x fun i => (d i).step :=
  (Ready.fixed _ _ R67.ε).div ((Ready.fixed _ _ 2).mul H.keys.card.coe)
omit [(i : I) → DecidableEq (T i)] in
theorem denoms :
    ∃ c : I → Chart,Small (fun i => (m i).size (x i)) (fun i => (c i).bits) ∧
      ∀ i,chartFor (c i) (m i) (d i) := by
  have hn := H.unit.cons
    ((H.unit.mul (Ready.fixed _ _ tick)).cons (Ready.fixed _ _ [ceiling]))
  obtain ⟨c,hc,hd⟩ := hn.numbers
  exact ⟨c,hc,fun i => ⟨hd _ _ (by simp),hd _ _ (by simp),hd _ _ (by simp)⟩⟩

theorem fee (hv : Ready m x v) (ha : Ready m x a) :
    Ready m x (fun i => Auction.recover (d i) (v i) (a i)) := by
  apply (ha.setMem H.keys).branch
  · intro J j y r he
    have ht : Ready (m ∘ j) y (fun i => (⟨a (j i),he i⟩ : ↥(d (j i)).keys)) := ha.via r
    exact ((H.keys.members.via r).readTable (hv.via r) ht).change fun i =>
      by rw [Auction.recover,dite_eq_left (he i)]
  intro J j y r he
  exact (Ready.fixed _ _ (0:ℚ)).change fun i => by rw [Auction.recover,dite_eq_right (he i)]

theorem prices (hv : Ready m x v) : CanCall m x fun i => (d i).shown (Auction.recover (d i) (v i)) := by
  intro J j y r u hu
  have hc := (H.priority r u hu).flag.ite (Ready.fixed _ _ R67.r) (Ready.fixed _ _ quoteCap)
  exact hc.ratMin ((H.via r).fee (hv.via r) hu)

theorem order (hv : Ready m x v) : Ready m x fun i => consult (d i) (b i) (v i) :=
  H.test (j:=id) (Fast.self m x) _ (H.prices hv)

theorem charge (hz : Ready m x z) :
    Ready m x fun i => Auction.advance (d i) (b i) (z i) := by
  have he := H.level (j:=id) (Fast.self m x) _ (H.prices hz.proj2.proj1)
  refine (hz.proj1.addNat (Ready.fixed _ _ 1)).zip (Ready.zip
      (H.keys.members.table (f:=fun i => (Auction.advance (d i) (b i) (z i)).2.1) ?_)
      hz.proj2.proj2)
  intro J j y r u hu
  have ht := ((H.keys.members.via r).readTable (hz.proj2.proj1.via r) hu)
  exact (Ready.fixed _ _ ceiling).ratMin (ht.add ((H.unit.via r).mul
    (he (j:=j) r _ hu.coerce).trimValue))

theorem buy (hz : Ready m x z) (hq : Ready m x q) :
    Ready m x fun i => purchase (d i) (z i) (q i) := by
  refine hz.proj1.zip (Ready.zip
      (H.keys.members.table (f:=fun i => (purchase (d i) (z i) (q i)).2.1) ?_)
      (hq.cons hz.proj2.proj2))
  intro J j y r u hu
  have ht := ((H.keys.members.via r).readTable (hz.proj2.proj1.via r) hu)
  exact (hu.coerce.setMem (hq.orderFields.proj2.proj1.via r)).ite
    (ht.subRat (H.unit.via r)) ht
end Accessible

end
end Tempo.Joint
