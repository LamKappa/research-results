import RP.SF165LP.Result
import RP.SF165LP.SparLetters

/-! Link the short-circuit convention in Algorithm 1 and the bit-level
output to the same solver as in the relaxation statement. -/
namespace R65.Journal
noncomputable section
open R67 R67.Net Finset Tempo.Source Tempo.Stack QCode
open scoped Classical

theorem empty_cheapest {V E D : Type} (g : Net V E D) (l : List (Finset E)) :
    g.cheapestOf ∅ l = ∅ := by
  induction l with
  | nil => rfl
  | cons z xs ih =>
    rw [Net.cheapestOf,ih]
    apply ite_eq_right
    have h0 : g.bill ∅ = 0 := sum_empty
    exact not_lt.mpr (h0.trans_le (g.bill_nn _))

/-- It is sound to stop and return the empty set on an already
served prefix, even if the uniform implementation expands idle slots. -/
theorem served_node {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
    [DecidableEq V] [DecidableEq E] [DecidableEq D]
    [QCode V] [QCode E] [QCode D] {g : Net V E D} {P : Finset E}
    (hs : g.serves P) (n : ℕ) :
    answer g (Orders.order E) (App.offer Rate.p3 App.span g) P n = ∅ := by
  cases n with
  | zero =>
    have hg := g.possible_iff.mpr ⟨P,hs⟩
    have hh := (g.ordinaryUpper hg _ (Orders.listed E) P).1
    apply eq_empty_of_forall_notMem
    intro e he
    exact hh.necessary e he (g.lift_serves hs subset_union_left)
  | succ n =>
    rw [unfold_step]
    have he : (App.offer Rate.p3 App.span g P).stop = ∅ := by
      rw [App.offer,dite_eq_right (show ¬App.Request g P from fun h => h.2.2 hs)]
      rfl
    rw [he]
    exact empty_cheapest g _

abbrev Report (s : Sheet) :=
  Option (Finset s.a.ID) × R67.Matrix.Problem s.a.ID s.a.Name

def report (s : Sheet) : Report s := (App.concrete s,Spar.compressed s)

def valid (s : Sheet) (y : Report s) : Prop :=
  Relaxation s y.2 ∧
    (y.1 = none ↔ ¬∃ H,s.a.graph.serves H) ∧
    ∀ A,y.1 = some A → Quality s y.2 A

theorem answer_unique (s : Sheet) {x y : Report s}
    (h : encode (word x) = encode (word y)) : x=y :=
  QCode.sep (Tempo.Bin.inj_wire h)

/-- Existence of a terminating execution, and the statement on every
terminal store. No termination time or partition is supplied as input. -/
theorem all_executions :
    ∃ b : Cmd, ∃ k : ℕ, ∀ s : Sheet,
      (∃ final t, Run b (bare (encode s.supply)) final t) ∧
      ∀ final t, Run b (bare (encode s.supply)) final t →
        final = bare (encode (word (report s))) ∧
        (∀ y : Report s, final = bare (encode (word y)) → y = report s) ∧
        (encode s.supply).length + t + (encode (word (report s))).length ≤
          min ((s.bits+2)^k) (((encode s.supply).length+2)^k) ∧ valid s (report s) := by
  obtain ⟨_,b,_,_,k,h⟩ := combined_time
  refine ⟨lower b,k,?_⟩
  intro s
  obtain ⟨_,_,_,n,hr,ht⟩ := h s
  refine ⟨⟨_,n,hr⟩,?_⟩
  intro final t h'
  obtain ⟨eq,et⟩ := h'.unique hr
  subst t
  refine ⟨eq,?_,ht,guarantee s⟩
  intro y ey
  exact answer_unique s (congrArg Store.a (ey.symm.trans eq))

end
end R65.Journal

