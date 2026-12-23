import Candidate.PriceOffers
namespace OnlineRTSP.Bit
open Stack Route

variable {I J : Type} {n : I → Nat} {s : I → Expr} {k t : I → Nat}
    {a : I → Tariff} {u z : I → Rat}

theorem Unary.travelScale (x : Unary n s k) : Unary n s (fun i => Route.travelScale (k i)) :=
  let d := x.plus (x.value.fixedLength 1)
  ((x.value.fixedLength (10^17)).times d).times d

theorem Unary.places (x : Unary n s k) : Unary n s (fun i => Route.places (k i)) :=
  ((x.value.fixedLength 8).times x).plus (x.value.fixedLength 4)

theorem Unary.coin (x : Unary n s k) : Ready n s (fun i => Route.coin (k i)) :=
  (x.value.const 1).ratDiv x.travelScale.value.ofNat

theorem Unary.maxUnit (x : Unary n s k) : Unary n s (fun i => Route.maxUnit (k i)) :=
  ((x.value.fixedLength 100).times x.travelScale).plus (x.value.fixedLength 1)

theorem Ready.upIndex (h : Ready n s z) (x : Unary n s k) :
    Ready n s (fun i => roundedUp (k i) (z i)) :=
  (h.ratDiv x.coin).ceil.posPart

structure Rack (n : I → Nat) (s : I → Expr) (a : I → Tariff) : Prop where
  value : Ready n s (fun i => (a i).weight)
  left : Ready n s (fun i => (a i).trip)
  pending : Ready n s (fun i => (a i).unseen)
  rate : ∀ j ∈ shares, Ready n s (fun i => (a i).bill j)
  well : ∀ i, (a i).Trusted

theorem Rack.pull (h : Rack n s a) (p : J → I) {y : J → Expr}
    (ctx : Ready (fun j => n (p j)) y (fun j => s (p j))) :
    Rack (fun j => n (p j)) y (fun j => a (p j)) :=
  ⟨h.value.pull p ctx,h.left.pull p ctx,h.pending.pull p ctx,fun t m => (h.rate t m).pull p ctx,
    fun _ => h.well _⟩

theorem Rack.top (h : Rack n s a) : Ready n s (fun i => (a i).top) :=
  ((h.left.const 2).ratMul h.left).ratDiv (h.left.const 3)

theorem Rack.slack (h : Rack n s a) : Ready n s (fun i => (a i).slack) :=
  (((h.value.const 3).ratMul h.value).ratDiv (h.value.const 2)).ratSub h.left

theorem Rack.ask (h : Rack n s a) (w : Ready n s z) {j : Nat} (m : j ∈ shares) :
    Ready n s (fun i => (a i).ask (z i) j) := by
  have b := (w.const (1-fraction j)).ratMul (h.slack.ratAdd w)
  exact (((h.rate _ m).ratSub b).ratDiv (w.const (fraction j))).ratSub (h.value.ratDiv (w.const 2))

theorem Rack.smallest (h : Rack n s a) (w : Ready n s z) :
    Ready n s (fun i => (a i).smallest (z i)) := by
  suffices aux : ∀ l : List Nat, l ⊆ shares → Ready n s
      (fun i => (l.map ((a i).ask (z i))).foldr max (a i).minimum) from aux shares (fun _ p => p)
  intro l;induction l with
  | nil => intro;exact h.pending.ratMin h.top
  | cons j l ih =>
    intro ok
    exact (h.ask w (ok (.head _))).ratMax (ih (fun _ m => ok (.tail _ m)))

theorem Rack.fixed (h : Rack n s a) (size : Unary n s k) :
    Ready n s (fun i => (a i).fixedBid (k i)) := by
  have v := h.top
  exact (v.const false).pair ((v.upIndex size).pair ((v.const 0).pair ((v.const 0).pair
    (v.pair (v.const 0)))))

theorem Rack.quote (h : Rack n s a) (size : Unary n s k) (i : Ready n s t) :
    Ready n s (fun j => (a j).item (k j) (t j)) := by
  have v := i.ofNat.ratMul size.coin
  have price := h.smallest v
  exact (i.const true).pair ((price.upIndex size).pair (i.pair ((i.const 0).pair (price.pair v))))

theorem Rack.options (h : Rack n s a) (size : Unary n s k) :
    Ready n s (fun i => (a i).options (k i)) := by
  have value := ((h.value.const 100).ratMul h.value).upIndex size
  have keys := size.maxUnit.part value (fun i => (h.well i).cap (k i))
  unfold Tariff.options
  apply (h.fixed size).cons
  apply keys.bins.mapWith
  intro y t ctx
  exact (h.pull Member.i ctx).quote ((size.reindex Member.i).after ctx) t

end OnlineRTSP.Bit
