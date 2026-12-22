import RP.SF167.FlowRows
namespace R67.Matrix
noncomputable section
open Finset
open scoped Classical
variable {V E D X Y : Type} [QCode V] [QCode E] [QCode D]

open Form
variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype D]
    (g : Net V E D) {P : Finset E} {z : Values E D} {es : List E} {n : ℕ}
    {a : Front E D} {M : Market E D} {f : D → E → ℚ} {x : E → ℚ}

variable (a : Front E D) (es : List E)


def observed (P : Finset E) := g.labels P (g.ordinary es P)
def refund (P : Finset E) (z : Values E D) (i : Mask D) :=
  if i ∈ observed g es P then z (.refund i) else 0

def total (x : E → Id E D) := Form.sum univ x g.cost

def receipts (P : Finset E) (i : Slot) :=
  let M := a P
  let T := Orders.rounded g P (g.ordinary es P) M
  Bid.secure M.bid (Pack.chosen T i)

def booked (P : Finset E) (i : Slot) := P ∪ (receipts g a es P i).buy
def earnings (P : Finset E) : Form (Id E D) :=
  Form.sum (observed g es P) Id.refund (a P).v

def received (P : Finset E) := p*(a P).C g

def rebate (P : Finset E) (i : Slot) : Form (Id E D) :=
  Form.sum ((receipts g a es P i).claim ∩ observed g es P) Id.refund (fun _ => 1)

omit [QCode V] [QCode E] [QCode D] in
theorem available {i : Mask D} :
    i ∈ observed g es P ↔ 0 < LP.y g es P i := by
  exact Net.exposure_iff.symm

omit [QCode V] [QCode E] [QCode D] in
theorem observed_bound (P : Finset E) : (observed g es P).card ≤ Net.letterBound V E :=
  g.labels_bound _ _

omit [Fintype D] [Fintype V] [DecidableEq V] [DecidableEq E] in
omit [QCode V] [QCode D] in
theorem total_eq (d : E → Id E D) (z : Values E D) :
    (total g d).eval z = g.value (z ∘ d) := eval_sum ..

omit [QCode V] [QCode E] [QCode D] in
theorem same_ticket (P : Finset E) (i : Slot) :
    receipts g a es P i = LP.ticket a g es P i := by
  dsimp only [receipts,Orders.rounded]
  rw [Jobs.same,Orders.exact_objective]
  rfl

omit [QCode V] [QCode E] [QCode D] in
theorem booked_eq (P : Finset E) (i : Slot) :
    booked g a es P i = LP.child a g es P i := by
  rw [booked,same_ticket];rfl

omit [QCode V] [QCode E] in
theorem earnings_eq (P : Finset E) (z : Values E D) :
    (earnings g a es P).eval z = (a P).earned (refund g es P z) := by
  rw [earnings,eval_sum,Market.earned]
  simp only [refund,ite_mul,zero_mul,← sum_filter]
  rw [filter_mem_eq_inter,univ_inter]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

omit [QCode V] [QCode E] in
theorem rebate_eq (P : Finset E) (i : Slot) (z : Values E D) :
    (rebate g a es P i).eval z = ∑ j ∈ (LP.ticket a g es P i).claim, refund g es P z j := by
  rw [rebate,eval_sum,same_ticket]
  simp only [refund,one_mul,sum_ite_mem]
end
end R67.Matrix
