import RP.Tempo.Till
namespace Tempo
open QCode Finset Rates Rates.Desk Auction
variable {I J : Type} {T B : I → Type} [∀ i,QCode (T i)] [∀ i,QCode (B i)]
    [∀ i,DecidableEq (T i)] {m : Scale}
    {x : I → Word} {j : J → I} {y : J → Word}
    {d : ∀ i,Desk (T i)} {b : ∀ i,Server (T i) (B i)}
    {s v : ∀ i,T i → ℚ} {l : ∀ i,List (T i × ℚ)}
    {w : ∀ i,Trade (T i) (B i)} {h : ∀ i,Buffer (T i) (B i)}
    {c : I → Chart}


instance tradeCode {T B : Type} [QCode T] [QCode B] : QCode (Trade T B) where
  word w := word (w.actual,w.names,w.cost)
  sep := by
    intro x y he
    have hh := QCode.sep he
    cases x;cases y;simp_all

instance bufferCode {T B : Type} [QCode T] [QCode B] : QCode (Buffer T B) where
  word h := word (h.seen,h.tab,h.bought)
  sep := by
    intro x y he
    have hh := QCode.sep he
    cases x;cases y;simp_all

omit [(i : I) → DecidableEq (T i)] in
theorem Ready.offerFields (hw : Ready m x w) :
    Ready m x (fun i => ((w i).actual,(w i).names,(w i).cost)) := hw

omit [(i : I) → DecidableEq (T i)] in
theorem Ready.buffer (hh : Ready m x h) :
    Ready m x (fun i => ((h i).seen,(h i).tab,(h i).bought)) := hh

omit [(i : I) → DecidableEq (T i)] in
theorem Ready.newBuffer {n : I → ℕ} {r : ∀ i,List (Trade (T i) (B i))}
    (hn : Ready m x n) (hl : Ready m x l) (hr : Ready m x r) :
    Ready m x (fun i => (⟨n i,l i,r i⟩:Buffer (T i) (B i))) :=
  hn.zip (hl.zip hr)

structure AuctionTime (m : Scale) (x : I → Word)
    (d : ∀ i,Desk (T i)) (b : ∀ i,Server (T i) (B i)) : Prop where
  keys : Ready m x (fun i => (d i).keys)
  far : CanCall m x (fun i => (d i).far)
  test : ∀ {J : Type} {j : J → I} {y : J → Word},Refines m x y j →
    ∀ s : ∀ t,T (j t) → ℚ, CanCall m y s →
    Ready m y (fun i => (b (j i)).test (s i))
  level : ∀ {J : Type} {j : J → I} {y : J → Word},Refines m x y j →
    ∀ s : ∀ t,T (j t) → ℚ, CanCall m y s →
    CanCall m y (fun i => (b (j i)).level (s i))

namespace AuctionTime
variable (e : AuctionTime m x d b)
include e
omit [(i : I) → DecidableEq (T i)] in
theorem via (r : Refines m x y j) :
    AuctionTime m y (fun i => d (j i)) (fun i => b (j i)) :=
  ⟨e.keys.via r,e.far.via r,fun t => e.test (r.comp t),fun t => e.level (r.comp t)⟩

omit [(i : I) → DecidableEq (T i)] in
theorem size : Meter m x (fun i => (d i).size) := e.keys.amount

omit [(i : I) → DecidableEq (T i)] in
theorem rounds : Meter m x (fun i => (d i).rounds) :=
  (Meter.fixed m x ((10^12)^3*2)).mul e.size

omit [(i : I) → DecidableEq (T i)] in
theorem fuel : Meter m x (fun i => (d i).fuel) :=
  (e.size.add (Meter.fixed m x 1)).mul e.rounds

omit [(i : I) → DecidableEq (T i)] in
theorem unit : Ready m x (fun i => (d i).step) :=
  (Ready.fixed m x Rates.ε).div ((Ready.fixed m x (2:ℚ)).mul e.size.ready.coe)

omit [(i : I) → DecidableEq (T i)] in
theorem denoms : ∃ c : I → Chart, Small (fun i => m.size (x i)) (fun i => (c i).bits) ∧
    ∀ i, Anchored (c i) m (d i) := by
  have ht := (Ready.fixed m x Rates.J).insert
    (e.unit.insert (e.unit.mul (Ready.fixed m x Rates.ε)).singleton)
  obtain ⟨c,he,hc⟩ := ht.setChart
  refine ⟨c,he,fun i => ⟨hc i _ ?_,hc i _ ?_,hc i _ ?_⟩⟩ <;> simp

theorem price (hl : Ready m x l) :
    CanCall m x (fun i => Auction.prices (d i) (l i)) :=
  e.keys.only hl.readPrices

theorem answer (hl : Ready m x l) :
    Ready m x (fun i => response (d i) (b i) (l i)) :=
  e.test (j:=id) (Fast.self m x) _ (e.price hl)

theorem raiseRate (hl : Ready m x l) :
    CanCall m x (fun i => (d i).setRate ((b i).level (Auction.prices (d i) (l i)))) := by
  have hv := e.level (j:=id) (Fast.self m x) _ (e.price hl)
  intro J j y r a ha
  exact (e.far r a ha).flag.ite (Ready.fixed m y Rates.ε) (hv r _ ha).trim

end AuctionTime
end Tempo
