import RP.SF18.Sales
import RP.SF18.RealWide
import RP.SF18.HighFromGraph

/-! Public data and the remaining, pointwise order-comparison obligation.
All tests and numbers of rounds are fixed before the comparison. -/
namespace RSF
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {i j : Mask D} {d : D}

structure Workshop (E D : Type) where
  far : Mask D → Bool
  rep : Mask D → D
  test : Relay.Users.Test (Mask D) (Bid E D)

namespace Net
variable (g)
def payWide (P F : Finset E) (h : History E) (s : E → Mask D)
    (lead : Finset V → Mask D) :=
  let Z := (g.records h P 0).get
  g.worldRebate P F Z univ (g.worldFee P F s Z lead) (g.fee Z univ)

def burden (Y T L : ℚ) := 2*u*(T-Y)-k*L+200*ε*T

variable {g} {hp : (g.labels P h).Nonempty}
    {s : E → Mask D} {lead : Finset V → Mask D}

theorem every_purchase (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty)
    (hf : g.Minimal P F) (hs : g.Routing P F s) (lead : Finset V → Mask D) :
    let w := g.payWide P F h s lead
    (∀ i, 0 ≤ w i ∧ w i ≤ g.publicTime P h i) ∧
    ∀ x : Bid E D, Bid.certified g P x →
      ∃ H ⊆ F \ (P ∪ x.buy), g.completes (P ∪ x.buy) H ∧
        g.bill H + ∑ j ∈ x.claim, w j ≤ g.bill F := by
  obtain ⟨j,hj⟩ := hp
  obtain ⟨a,ha,_⟩ := mem_image.mp hj
  have hr := many_refund lead hf hs (g.ledger_funded hh)
    (g.fee_spec _ _).1 ⟨a,ha⟩
  exact ⟨hr.1,fun x hx => hr.2 _ (fun i : ↥x.masks => i.val) _
    (fun i => hx.1 _ i.property) hx.2⟩

variable [Fintype E]
def counter (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (q : Workshop E D) := g.wall P h hp q.far q.rep

def release (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (q : Workshop E D) (S : Finset E) : Market E D :=
  let d := g.counter P h hp q
  Sale.exportBook S (d.output q.test) d.order.rounds

structure Compares (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (q : Workshop E D) : Prop where
  member : ∀ i ∈ g.labels P h, i (q.rep i) ≠ 0
  sells : let d := g.counter P h hp q
          ∀ t, Relay.pricesOK d.order t → ∀ z, q.test t = some z →
           d.order.Used t z ∧ d.order.Remote z ∧ g.Proper P h z
  rejects : let d := g.counter P h hp q
            ∀ F, g.Minimal P F → ∀ A p K L,
              g.Groups P h A p (realIds V (P ∪ F)) K L →
              ∃ s lead, g.Routing P F s ∧
              ∀ t, Relay.pricesOK d.order t → q.test t = none →
                (∀ i ∈ d.order.keys, d.available t i) →
                d.order.Admitted t (d.level t) (g.payWide P F h s lead)
                  (burden (g.volume h P) (g.bill F) L)

variable {q : Workshop E D} (hh : g.Progress P g.cost h)
    (hc : g.Compares P h hp q)

include hh hc
theorem sold_book (a : g.HighRun P h) (hf : g.Minimal P F) :
    let M := g.release P h hp q a.actual
    M.Local g P (g.publicTime P h) (g.volume h P) ∧ Nonempty (M.Ready g P h F) := by
  intro M
  let Y := g.volume h P
  let T := g.bill F
  let d := g.counter P h hp q
  obtain ⟨K,L,he,hy,_,hs⟩ := a.analysis hh hf.serves
  obtain ⟨s,lead,hr,ha⟩ := hc.rejects _ hf _ _ _ _ he
  let w := g.payWide P F h s lead
  obtain ⟨hm,hb⟩ := every_purchase hh hp hf hr lead
  have ht : d.Implements q.test w (burden Y T L) (g.Proper P h) :=
    ⟨statistics hh hc.member q.far,fun _ _ => hm _,hc.sells,ha⟩
  obtain ⟨hv,_,hn,hd,hl⟩ := Relay.Users.accrued ht
  have heq : d.order.Y = Y := labels_sum hh
  rw [heq] at hd hl
  refine ⟨Sale.valid hv hh (a.feasible hh) d.order.rounds_pos hn hd,
    ⟨⟨w,⟨hm,L,hy,hs,?_⟩,hb⟩⟩⟩
  have hyt : Y ≤ T := (g.vol_cover hh g.nn (g.covers_true hf.serves)).trans_eq (g.value_true F)
  have ht0 : 0 ≤ T := g.bill_nn F
  show k*L+p*(Sale.exportBook a.actual (d.output q.test) d.order.rounds).C g -
    J*(Sale.exportBook a.actual (d.output q.test) d.order.rounds).earned w ≤ 2*u*(T-Y)+compErr*T
  rw [Sale.value hv,Sale.gain hv,J_eq]
  unfold burden at hl
  change p*_ - p*r*_ ≤ 2*u*(T-Y)-k*L+200*ε*T+5*ε*Y at hl
  unfold compErr; unfold ε at hl ⊢
  linarith only [hl,hyt,ht0]

end Net
end
end RSF
