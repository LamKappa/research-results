import RP.SF167.RowAmounts
namespace R67.Matrix
noncomputable section
open Finset
open scoped Classical
variable {V E D X Y : Type} [DecidableEq D] [QCode V] [QCode E] [QCode D]

open Form
variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype D]
    (g : Net V E D) {P : Finset E} {z : Values E D} {es : List E} {n : ℕ}
    {a : Front E D} {M : Market E D} {f : D → E → ℚ} {x : E → ℚ}

variable (a : Front E D) (es : List E)


def limits (P : Finset E) : Rows (Id E D) :=
  each (observed g es P) fun i =>
    [⟨constant 0,var (.refund i)⟩,⟨var (.refund i),constant (refundCap*LP.y g es P i)⟩]

def control (P : Finset E) : Rows (Id E D) :=
  let Y := g.ordinaryY es P
  let T := total g Id.edge
  let low := times k (var (Id.top : Id E D))
  [⟨var Id.top,constant Y⟩,
    ⟨constant (g.bill (a P).stop),
      (((constant (2*u*Y)).plus (times haltWeight T)).plus low).shift (quoteSlack*k*Y)⟩,
    ⟨(low.shift (received g a P)).plus (times (-J) (earnings g a es P)),
      (times (2*u) (T.shift (-Y))).plus (times compErr T)⟩]

def constrains (P : Finset E) (x : E → ℚ) (w : Mask D → ℚ) (L : ℚ) :=
  L ≤ g.ordinaryY es P ∧
  g.bill (a P).stop ≤ 2*u*g.ordinaryY es P + haltWeight*g.value x + k*L +
    quoteSlack*k*g.ordinaryY es P ∧
  k*L+p*(a P).C g - J*(a P).earned w ≤
    2*u*(g.value x-g.ordinaryY es P)+compErr*g.value x

omit [DecidableEq D] [QCode V] [QCode E] in
theorem limits_eq :
    holds (limits g es P) z ↔ ∀ i, 0 ≤ refund g es P z i ∧ refund g es P z i ≤ refundCap*LP.y g es P i := by
  rw [limits,every]
  simp only [holds,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,eval_constant,eval_var]
  constructor
  · intro h i
    by_cases hi : i ∈ observed g es P
    · rw [refund,ite_eq_left hi]
      exact h _ hi
    rw [refund,ite_eq_right hi]
    exact ⟨le_rfl,mul_nonneg ref_pos.le (g.public_nn _ _ _)⟩
  intro h i hi
  simpa only [refund,ite_eq_left hi] using h i

omit [DecidableEq D] [QCode V] in
theorem control_eq :
    holds (control g a es P) z ↔
      constrains g a es P (edges z) (refund g es P z) (z .top) := by
  simp only [control,holds,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    forall_eq,eval_constant,eval_var,eval_times,eval_plus,eval_shift,earnings_eq,
    total_eq,received,constrains,sub_eq_add_neg,neg_mul]
  rfl

def gate (P : Finset E) (i : Slot) : Rows (Id E D) :=
  let x := total g Id.edge
  each univ (fun e => [⟨var (.child i (.edge e)),var (.edge e)⟩]) ++
    [⟨(x.rename (.child i)).plus (rebate g a es P i),x⟩]

omit [DecidableEq D] [QCode V] in
theorem gate_eq (i : Slot) :
    holds (gate g a es P i) z ↔
    (∀ e, edges (z ∘ Id.child i) e ≤ edges z e) ∧
      g.value (edges (z ∘ Id.child i)) +
      (∑ j ∈ (LP.ticket a g es P i).claim, refund g es P z j) ≤ g.value (edges z) := by
  dsimp only [gate]
  rw [both,every]
  simp only [mem_univ,true_implies,holds,List.mem_singleton,
    forall_eq,eval_var,eval_plus,eval_rename,rebate_eq,total_eq]
  rfl
end
end R67.Matrix
