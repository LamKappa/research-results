import RP.SF165LP.Termination

/- Independent downstream contract for the frozen journal theorem. -/
set_option autoImplicit false
namespace IndependentSFJournal
noncomputable section
open Finset R67 R67.Net R67.Matrix R65 R65.Journal Tempo.Source
open scoped Classical

/-- Quantification over list positions retains parallel edges, repeated or reversed
demands, the ambient vertex count, and all nonnegative rational encodings. -/
theorem input_domain (n : ℕ) (es : List (R67.Input.Edge n)) (ds : List (Fin n × Fin n)) :
    ∃ s : Sheet, s.n = n ∧ s.a.edges.length = es.length ∧
      s.a.needs.length = ds.length ∧
      s.count = es.length + ds.length := ⟨⟨n,⟨es,ds⟩⟩,rfl,rfl,rfl,rfl⟩

theorem numerators_denominators (c : ℚ) (hc : 0 ≤ c) :
    ∃ u v : ℕ, 0 < v ∧ (u : ℚ) / (v : ℚ) = c := by
  obtain ⟨u,k,h⟩ := R67.Input.represent c hc
  exact ⟨u,k+1,Nat.succ_pos _,h⟩

/-- The same physical edge set is delivered for every real LP point. -/
theorem full_graph_point (s : Sheet) (A : Finset s.a.ID) (ha : App.concrete s = some A)
    (z : Key s.a.ID s.a.Name → ℝ) (hz : RealHolds (Spar.compressed s).rows z) :
    (∀ d : Fin s.a.needs.length, s.a.graph.walk A (s.a.needs.get d).1 (s.a.needs.get d).2) ∧
    (∀ e ∈ A, ¬s.a.graph.walk (A.erase e) (s.a.graph.ends e).1 (s.a.graph.ends e).2) ∧
    (∀ e, 0 ≤ z (.original e) ∧ z (.original e) ≤ 1) ∧
    (∀ l : Fin s.n → Bit, s.a.graph.sig l ≠ 0 →
       1 ≤ ∑ e, (s.a.graph.cap l e : ℝ) * z (.original e)) ∧
    (10000 : ℝ) * (s.a.graph.bill A : ℝ) ≤
       16563 * (∑ e, (s.a.graph.cost e : ℝ) * z (.original e)) := by
  have h := guarantee s
  have q := h.2.2 A ha
  have c := h.1.original_cuts z hz
  have b := q.fractional z hz
  rw [c.2] at b
  refine ⟨q.demands,q.forest,c.1.1,c.1.2,?_⟩
  change (10000 : ℝ) * (s.a.graph.bill A : ℝ) ≤
    16563 * (∑ e, (s.a.graph.cost e : ℝ) * realOriginal z e)
  linarith only [b]

/-- Both directions for any zero--one vector with fully unrestricted redundant edges. -/
theorem all_binary_vectors (s : Sheet) (x : s.a.ID → ℝ) (hx : ∀ e, x e = 0 ∨ x e = 1) :
    (∃ z : Key s.a.ID s.a.Name → ℝ, (∀ e, z (.original e) = x e) ∧
      RealHolds (Spar.compressed s).rows z) ↔
      ∀ d : s.a.Name, s.a.graph.walk (univ.filter (fun e => x e = 1))
        (s.a.needs.get d).1 (s.a.needs.get d).2 := by
  let H : Finset s.a.ID := univ.filter (fun e => x e = 1)
  have eqx : (fun e => (paidBits H e : ℝ)) = x := by
    funext i
    rcases hx i with h|h <;> simp [H,paidBits,h]
  have h := binary_projection s H
  rw [eqx] at h
  constructor
  · rintro ⟨z,hx,hz⟩
    exact h.mp ⟨z,funext hx,hz⟩
  intro hH
  obtain ⟨z,he,hz⟩ := h.mpr hH
  exact ⟨z,congrFun he,hz⟩

/-- Original empty-prefix feasibility, failure, and true rational optima over all
real assignments, including a zero optimum. -/
theorem optima_and_failure (s : Sheet) :
    (App.concrete s = none ↔ ¬∃ z : Key s.a.ID s.a.Name → ℝ,
      RealHolds (Spar.compressed s).rows z) ∧
    (∀ A, App.concrete s = some A → ∃ (x : s.a.ID → ℚ) (z : Values s.a.ID s.a.Name),
      s.a.graph.Covers ∅ x ∧ (∀ e, x e ≤ 1) ∧ holds (Spar.compressed s).rows z ∧
      IsLeast (cutBox s.a.graph) (s.a.graph.value x : ℝ) ∧
      IsLeast (realCosts (Spar.compressed s)) ((Spar.compressed s).minimize.eval z : ℝ) ∧
      s.a.graph.value x ≤ (Spar.compressed s).minimize.eval z ∧
      (Spar.compressed s).minimize.eval z ≤ s.a.graph.opt ∅ ∧
      s.a.graph.opt ∅ ≤ s.a.graph.bill A ∧
      (10000 : ℚ) * s.a.graph.bill A ≤ 16563 * (Spar.compressed s).minimize.eval z ∧
      (s.a.graph.opt ∅ = 0 → s.a.graph.bill A = 0)) := by
  obtain ⟨rel,reject,qual⟩ := guarantee s
  have hh : (∃ z, RealHolds (Spar.compressed s).rows z) ↔ ∃ H, s.a.graph.serves H := by
    constructor
    · rintro ⟨z,hz⟩
      exact rel.feasible.mp ⟨_,z,hz,rfl⟩
    · intro hg
      obtain ⟨_,z,hz,_⟩ := rel.feasible.mpr hg
      exact ⟨z,hz⟩
  refine ⟨reject.trans hh.not.symm,?_⟩
  intro A ha
  obtain ⟨x,z,cut,ub,hz,hm,hm',h₁,h₂,h₃,h₄⟩ := (qual A ha).minima
  refine ⟨x,z,cut,ub,hz,hm,hm',h₁,h₂,h₃,?_,((App.delivered s).2 A ha).2.2⟩
  linarith only [h₄]

/-- Finiteness on the columns actually printed, not on the infinite namespace
of possible slot addresses; the bound includes each side, objective, and columns. -/
theorem printed_matrix (s : Sheet) :
    (∀ c : ℝ, c ∈ realCosts (Spar.compressed s) ↔
      ∃ u : ↥(Spar.columns (Spar.compressed s)) → ℝ,
        RealHolds (Spar.compressed s).rows (Spar.fill (Spar.compressed s) u) ∧
        (Spar.compressed s).minimize.real (Spar.fill (Spar.compressed s) u) = c) ∧
    (Spar.compressed s).rows.length + (Spar.cells (Spar.compressed s).rows).length +
      (Spar.compressed s).minimize.terms.length + (Spar.columns (Spar.compressed s)).card ≤
      Spar.coefficient * (s.a.edges.length + s.a.needs.length + 1)^2 ∧
    (∀ e, Id.original e ∈ Spar.columns (Spar.compressed s)) ∧
    (∀ w ∈ Spar.terms (Spar.compressed s), w.2 ≠ 0) := by
  refine ⟨Spar.real_finite _,?_,Spar.sheet_original_mem s,Spar.sheet_nonzero s⟩
  rw [Spar.terms_eq]
  exact Spar.sheet_dimensions s

/-- Rational inputs need one signed flow for each named demand; neither the
capacities nor conservation admit a shared flow substituted for the whole list. -/
theorem rational_input_flows (s : Sheet) (z : Values s.a.ID s.a.Name)
    (hz : holds (Spar.compressed s).rows z) :
    (∀ e, edges z e ≤ original z e) ∧
    (∀ e, s.a.core.walk ∅ (s.a.core.ends e).1 (s.a.core.ends e).2 → edges z e = 0) ∧
    ∀ d : s.a.Name,
        (∀ e, -(edges z e) ≤ flows z d e ∧ flows z d e ≤ edges z e) ∧
        ∀ v, s.a.core.required (tag (s.a.core.block ∅ v)) d =
          ∑ e, s.a.core.delta (tag (s.a.core.block ∅ v)) e * flows z d e := by
  have h := (matrix_rows s.a.core (ledger s.a.core) (avg s.a.core) (Orders.order s.a.ID)).mp
    ((Spar.sheet_rat_rows s z).mp hz)
  exact ⟨h.2.1,h.2.2.1.zero,h.2.2.1.feasible⟩

section Physical
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [DecidableEq D] [QCode V] [QCode E] [QCode D]
  (g : Net V E D)

theorem single_ledger (P F : Finset E) (hp : App.Request g P) (hf : g.Minimal P F) :
    ∃ (w : Mask D → ℚ) (A : ℚ),
      (∀ i, 0 ≤ w i ∧ w i ≤ (Sale.M:ℚ) * (R67.LP.y g (Orders.order E) P i)) ∧
      pricesOK g (ledger g) (avg g) (Orders.order E) P (g.bill F) A w ∧
      ∀ j : Sale.Slot, ∃ R ⊆ F,
        g.Minimal (P ∪ (App.offer Rate.p3 App.span g P).take j) R ∧
        g.bill R + (∑ i ∈ (invoice g (ledger g) (Orders.order E) P j).claim, w i) ≤
          g.bill F := by
  have h := (compare full_procurement hp.1).residuals hp.2.1 hp.2.2 hf
  obtain ⟨w,A,hw,hA,hj⟩ := h
  refine ⟨w,A,hw,hA,?_⟩
  intro j
  obtain ⟨R,hr1,hr2,hr3⟩ := hj j
  rw [same_slots hp j]
  exact ⟨R,hr1,hr2,hr3⟩

/-- Every active parent's child only discards the same edge coordinates. -/
theorem fractional_children (P : Finset E) (n : ℕ) (z : Values E D)
    (hp : ¬g.serves P)
    (hz : holds (tree g (ledger g) (avg g) (Orders.order E) (n+1) P) z) :
    ∀ j : Sale.Slot, (∀ e, z (emb j (.edge e)) ≤ z (.edge e)) ∧
      g.value (fun e => z (emb j (.edge e))) +
       (∑ i ∈ (invoice g (ledger g) (Orders.order E) P j).claim,
         refund g (Orders.order E) P z i) ≤ g.value (edges z) := by
  have h := ((tree_step g (ledger g) (avg g) (Orders.order E)).mp hz).2 hp
  exact fun j => ⟨(h.2.2 j).1,(h.2.2 j).2.1⟩

theorem sparse_at_call (P : Finset E) (j : Sale.Slot) :
    (R67.Matrix.observed g (Orders.order E) P).card ≤ 2*Fintype.card V ∧
    Spar.size (caps g (Orders.order E) P ++ charges g (ledger g) (avg g) (Orders.order E) P)
        ≤ 3*Fintype.card E + 10*Fintype.card V + 6 ∧
    Spar.size (across g (ledger g) (Orders.order E) P j)
        ≤ 5*Fintype.card E + 2*Fintype.card V + 1 :=
  ⟨Spar.observed_linear g _ P,Spar.local_linear g _ _ _ P,Spar.across_linear g _ _ P j⟩

theorem explicit_stop (P : Finset E) (h : g.serves P) (n : ℕ) :
    answer g (Orders.order E) (App.offer Rate.p3 App.span g) P n = ∅ :=
  served_node h n

end Physical

open R65.Stop in
theorem preresampling {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [QCode V] [QCode E] (d : Domain V E D) (k t n : ℕ) (s : State V E) :
    (trialMean d k t 0 s = d.g.bill s.1.1 + d.low s + Units.mass d.p (d.fresh s)) ∧
    trialMean d k t (n+1) s =
      Units.bulk * trialMean d k (t+1) n (d.next k t s none) +
      Units.weight * ∑ j : Units.Cell, trialMean d k (t+1) n (d.next k t s (some j)) :=
  ⟨rfl,rfl⟩

/-- The old ratio is never a hypothesis. Check the exact finite schedule
and distinguish the accumulated 141σ from the separate response allowance. -/
theorem scalar_ledger :
    Cfg.r=16563/10000 ∧ Cfg.p=2/(2*Cfg.a+2+Cfg.w) ∧
    Cfg.u=1-Cfg.p*Cfg.a ∧ Cfg.N=62152656 ∧ Cfg.ν=1/1000000 ∧
    R65.depth Sale.M = 19258036455460*Sale.M ∧
    R65.Ledger.margin = 1100000*Cfg.ε+141*Cfg.σ ∧
    (1100910+10)*Cfg.ε+141*Cfg.σ+Cfg.δ ≤ 8/(10:ℚ)^7 ∧
    Cfg.tol=805306 ∧ Cfg.scale=268435456000000 ∧
    Cfg.σ=805336/268435456000000 ∧
    R65.Ledger.residue = Cfg.σ+2*(10/(10:ℚ)^15+10*(10:ℚ)^15/(10:ℚ)^32) ∧
    Cfg.p*(9/(10:ℚ)^7)+Cfg.p*R65.Ledger.residue+5*Cfg.ε ≤ Cfg.ν := by
  repeat' apply And.intro
  all_goals first | rfl | norm_num [R65.Ledger.margin,R65.Ledger.residue,R65.Smooth.penalty,
    R65.Smooth.breadth,R65.Smooth.length,Cfg.r,Cfg.p,Cfg.a,Cfg.w,Cfg.u,Cfg.ε,Cfg.σ,Cfg.δ,Cfg.ν]

open Tempo Tempo.Stack QCode in
theorem exact_program :
    (∃ p : Tempo.Program, ∃ k d : ℕ, ∀ s : Sheet,
      ∃ t, Tempo.Joint.Trace p s.supply (word (App.concrete s,Spar.compressed s)) t ∧
        Tempo.Joint.bill .cells t ≤ (s.count+2)^k ∧ Tempo.Joint.bill .limbs t ≤ (s.bits+2)^d) ∧
    (∃ b : Cmd, ∃ k : ℕ, ∀ s : Sheet,
      (∃ u t, Run b (bare (encode s.supply)) u t) ∧
      ∀ u t, Run b (bare (encode s.supply)) u t →
        u=bare (encode (word (App.concrete s,Spar.compressed s))) ∧
        (encode s.supply).length+t+(encode (word (App.concrete s,Spar.compressed s))).length ≤
           min ((s.bits+2)^k) (((encode s.supply).length+2)^k)) ∧
    (∃ b : Cmd, ∃ k : ℕ, ∀ s : Sheet,
      Complete b (encode s.supply) (R67.Wire.table (Spar.compressed s))
        (min ((s.bits+2)^k) (((encode s.supply).length+2)^k)) ∧
      ∀ Z : R67.Matrix.Problem s.a.ID s.a.Name, ∀ u,
        Complete b (encode s.supply) (R67.Wire.table Z) u → Z=Spar.compressed s) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨p,_,k,d,_,hp⟩ := combined_time
    refine ⟨p,k,d,fun s => ?_⟩
    obtain ⟨t,ht,_,hc,hl,_⟩ := (hp s).1.history
    exact ⟨t,ht,hc,hl⟩
  · obtain ⟨b,k,h⟩ := all_executions
    refine ⟨b,k,fun s => ⟨(h s).1,?_⟩⟩
    intro u t hr
    have h' := (h s).2 u t hr
    exact ⟨h'.1,h'.2.2.1⟩
  obtain ⟨b,k,h⟩ := write_matrix
  exact ⟨b,k,fun s => ⟨(h s).1,(h s).2.1⟩⟩

end
end IndependentSFJournal
#print axioms IndependentSFJournal.full_graph_point
#print axioms IndependentSFJournal.all_binary_vectors
#print axioms IndependentSFJournal.optima_and_failure
#print axioms IndependentSFJournal.printed_matrix
#print axioms IndependentSFJournal.rational_input_flows
#print axioms IndependentSFJournal.single_ledger
#print axioms IndependentSFJournal.fractional_children
#print axioms IndependentSFJournal.sparse_at_call
#print axioms IndependentSFJournal.explicit_stop
#print axioms IndependentSFJournal.preresampling
#print axioms IndependentSFJournal.scalar_ledger
#print axioms IndependentSFJournal.exact_program
#print axioms IndependentSFJournal.input_domain
#print axioms IndependentSFJournal.numerators_denominators
