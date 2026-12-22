import RP.SF167.PriceBound
import RP.SF167.Dictionary
import RP.SF167.HighFromGraph

/-! Passage from public successful searches and comparison of failed
searches to physical supports. All accepted orders keep real edge IDs. -/
namespace R67.Pricing
noncomputable section
open Finset Auction
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    (g : Net V E D) (P : Finset E) (h : History E)
abbrev Order (E D : Type) := Trade (Mask D) (Bid E D)
abbrev Search (E D : Type) := Server (Mask D) (Bid E D)

def priority (i : Mask D) : Bool := decide (g.lastVisit P h i < g.publicTime P h i)
def desk (hp : (g.labels P h).Nonempty) : Desk (Mask D) where
  keys := g.labels P h
  y := g.publicTime P h
  positive _ := Net.exposure_iff.mpr
  active := hp
  priority := priority g P h

def accepted (t : Order E D) :=
  t.names=t.actual.claim ∧ t.cost=g.bill t.actual.buy ∧ t.names ⊆ g.labels P h ∧
  t.names.Nonempty ∧ Bid.certified g P t.actual

def book (S : Finset E) (xs : List (Order E D)) (T : ℕ) : Market E D where
  stop := S
  count := xs.length
  bid i := (xs.get i).actual
  mass _ := 1/T
  nn _ := by positivity

variable {g P h} {S : Finset E} {xs : List (Order E D)} {T : ℕ}
    (ok : ∀ x ∈ xs, accepted g P h x)
include ok
theorem value : (book S xs T).C g = totalCost xs / T := by
  rw [totalCost,← Net.sum_get,div_eq_mul_inv,Finset.sum_mul]
  change (∑ i, 1/(T:ℚ)*g.bill (xs.get i).actual.buy) = _
  exact sum_congr rfl fun i _ => by rw [(ok _ (xs.get_mem i)).2.1]; ring

theorem count (j : Mask D) :
    (book S xs T).v j = Desk.asked j xs / T := by
  rw [Desk.asked,← Net.sum_get,div_eq_mul_inv,Finset.sum_mul]
  change (∑ i, if j ∈ (xs.get i).actual.claim then 1/(T:ℚ) else 0) = _
  apply sum_congr rfl
  intro i _
  rw [(ok _ (xs.get_mem i)).1]
  split <;> simp [one_div]

theorem gain (w : Mask D → ℚ) :
    (book S xs T).earned w = totalRefund w xs / T := by
  unfold Market.earned Market.v
  rw [←Bid.ledger_sum,totalRefund,← Net.sum_get,div_eq_mul_inv,Finset.sum_mul]
  change (∑ i, 1/(T:ℚ)*∑ j ∈ (xs.get i).actual.claim,w j) = _
  apply sum_congr rfl
  intro i _
  rw [share,(ok _ (xs.get_mem i)).1]
  ring

theorem valid (hh : g.Progress P g.cost h)
    (hst : g.completes P S ∧ g.bill S ≤ 2*g.volume h P) (hr : 0 < T)
    (hm : ∀ i ∈ g.labels P h, Desk.asked i xs / T ≤ massCap)
    (hs : totalCost xs/T ≤ quoteCap*massCap*g.volume h P) :
    (book S xs T).Local g P (g.publicTime P h) (g.volume h P) := by
  have hT : (1:ℚ) ≤ T := by exact_mod_cast hr
  refine ⟨hst.1,hst.2,fun i => (ok _ (xs.get_mem i)).2.2.2.2,?_,?_,?_,?_,?_⟩
  · intro i hi
    have hh' := ok _ (xs.get_mem i)
    exact Net.label_ne hh (hh'.2.2.1 (hh'.1.symm ▸ hi)) rfl
  · intro i
    have hh' := ok _ (xs.get_mem i)
    obtain ⟨j,hj⟩ := hh'.2.2.2.1
    exact ⟨j,hh'.1 ▸ hj,Net.exposure_iff.mpr (hh'.2.2.1 hj)⟩
  · intro _
    exact (div_le_one (by exact_mod_cast hr : 0 < (T:ℚ))).mpr hT
  · intro i
    rw [count ok]
    by_cases hi : i ∈ g.labels P h
    · exact hm i hi
    rw [Desk.asked,←Net.sum_get,sum_eq_zero]
    · rw [zero_div];exact cap_pos.le
    · intro j _
      exact ite_eq_right (fun h' => hi ((ok _ (xs.get_mem j)).2.2.1 h'))
  · rw [value ok]
    exact hs
omit ok

def issue (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (q : Search E D) (S : Finset E) : Market E D :=
  book S ((desk g P h hp).sales q) (desk g P h hp).rounds

theorem desk_sum (hh : g.Progress P g.cost h) (hp : (g.labels P h).Nonempty) :
    (desk g P h hp).Y = g.volume h P := Net.labels_sum hh

def burden (Y T L : ℚ) := 2*u*(T-Y)-k*L+10000*ε*T
def removal (g : Net V E D) (P F : Finset E) (w : Mask D → ℚ) :=
  ∀ b : Bid E D, Bid.certified g P b →
    ∃ H ⊆ F \ (P ∪ b.buy), g.completes (P ∪ b.buy) H ∧
      g.bill H + ∑ j ∈ b.claim, w j ≤ g.bill F

structure Response (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (q : Search E D) (F : Finset E)
    (L : ℚ) (w : Mask D → ℚ) : Prop where
  bounds : ∀ i, 0 ≤ w i ∧ w i ≤ refundCap*g.publicTime P h i
  refunds : removal g P F w
  orders : (desk g P h hp).Correct q w (burden (g.volume h P) (g.bill F) L) (accepted g P h)

variable {hp : (g.labels P h).Nonempty} {q : Search E D} {F : Finset E}
    {L : ℚ} {w : Mask D → ℚ}

theorem Response.local_ok (a : Response g P h hp q F L w)
    (hh : g.Progress P g.cost h) (hs : g.completes P S ∧ g.bill S ≤ 2*g.volume h P) :
    (issue g P h hp q S).Local g P (g.publicTime P h) (g.volume h P) := by
  have hc := Desk.cost_cap a.orders
  rw [desk_sum hh hp] at hc
  exact valid (Desk.allowed_sales a.orders) hh hs (desk ..).rounds_pos
    (fun _ hi => Desk.demand_cap a.orders hi) hc

theorem Response.ledger (a : Response g P h hp q F L w)
    (hh : g.Progress P g.cost h) (hT : g.volume h P ≤ g.bill F) :
    let M := issue g P h hp q S
    k*L+p*M.C g-J*M.earned w ≤ 2*u*(g.bill F-g.volume h P)+compErr*g.bill F := by
  have hc := Desk.normalized a.orders
  rw [desk_sum hh hp,burden] at hc
  dsimp only [issue]
  rw [value (Desk.allowed_sales a.orders),gain (Desk.allowed_sales a.orders)]
  unfold compErr ε
  unfold ε at hc
  linarith only [hc,hT,g.bill_nn F]

theorem Response.ready [Fintype E] (a : Response g P h hp q F L w)
    (hh : g.Progress P g.cost h) (hF : g.Minimal P F) (hL : L ≤ g.volume h P)
    (high : g.bill S ≤ 2*u*g.volume h P+haltWeight*g.bill F+k*L+quoteSlack*k*g.volume h P) :
    Nonempty ((issue g P h hp q S).Ready g P h F) := by
  have ht : g.volume h P ≤ g.bill F := (g.vol_cover hh g.nn
    (g.covers_true hF.serves)).trans_eq (g.value_true _)
  refine ⟨⟨w,⟨a.bounds,L,hL,high,a.ledger hh ht⟩,?_⟩⟩
  exact fun b hb _ => a.refunds b hb
end
end R67.Pricing
