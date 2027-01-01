import RP.SF165LP.Termination

set_option autoImplicit false
namespace IndependentSFBoundaries
noncomputable section
open Finset R67 R67.Net R67.Matrix R65 R65.Journal Tempo.Source
open scoped Classical

/-- Read every original, signed commodity constraint directly on an arbitrary
real assignment to the compressed support at an arbitrary prefix. -/
theorem real_signed_rows {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
    [DecidableEq V] [DecidableEq E] [QCode V] [QCode E] [QCode D] (g : Net V E D)
    (P : Finset E) (z : Key E D → ℝ) (hz : RealHolds (Spar.supportRows g P) z) :
    (∀ e, 0 ≤ z (.edge e) ∧ z (.edge e) ≤ 1) ∧
    (∀ e, g.walk P (g.ends e).1 (g.ends e).2 → z (.edge e) = 0) ∧
    ∀ d : D, (∀ e, -z (.edge e) ≤ z (.flow d e) ∧ z (.flow d e) ≤ z (.edge e)) ∧
      ∀ W ∈ g.parts P, (g.required (tag W) d : ℝ) =
        ∑ e, (g.delta (tag W) e : ℝ) * z (.flow d e) := by
  rw [Spar.supportRows,Spar.real_both,Spar.real_each] at hz
  obtain ⟨hc,hf⟩ := hz
  rw [R67.Matrix.capacities,Spar.real_each] at hc
  have bounds (e : E) : 0 ≤ z (.edge e) ∧ z (.edge e) ≤ (capacity g P e : ℝ) := by
    simpa [RealHolds, Form.real, Form.var, Form.constant] using hc e (mem_univ e)
  refine ⟨?_,?_,?_⟩
  · intro e
    refine ⟨(bounds e).1,(bounds e).2.trans ?_⟩
    unfold capacity
    split <;> norm_num
  · intro e he
    have hh := (bounds e).2
    simp [capacity,R67.Net.Band.Desk.can_test,he] at hh
    exact le_antisymm hh (bounds e).1
  · intro d
    obtain ⟨hguard,hblock⟩ := (Spar.real_both _ _ _).mp (hf d (mem_univ d))
    rw [guarded,Spar.real_each] at hguard
    rw [Spar.blockRows,Spar.real_each] at hblock
    constructor
    · intro e
      simpa [RealHolds,Form.real,Form.var,Form.times] using hguard e (mem_univ e)
    intro W hw
    have h := hblock W hw
    simp only [RealHolds,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,
      Spar.real_sum] at h
    have he := Spar.real_incident g W d z
    rw [Spar.real_sum,Spar.real_sum] at he
    simpa [Form.real,Form.constant] using (le_antisymm h.1 h.2).trans he

/-- The support above is present before any free-edge contraction in the
very same real sparse system returned together with the forest. -/
theorem real_input_support (s : Sheet) (z : Key s.a.ID s.a.Name → ℝ)
    (hz : RealHolds (Spar.compressed s).rows z) :
    RealHolds (Spar.supportRows s.a.core ∅) z := by
  have h := (Spar.sheet_real_rows s z).mp hz
  change RealHolds (root s.a.ID s.a.Name ++ (supports s.a.core ∅ ++ _)) z at h
  exact (Spar.real_support s.a.core ∅ z).mpr
    ((Spar.real_both _ _ _).mp ((Spar.real_both _ _ _).mp h).2).1

/-- Relabeling the matrix by repeated occurrences of the same prefix is safe:
the complete child slot ID and its local column are recovered together. -/
theorem separate_slot_columns {E D : Type} (t u : Sale.Slot) (i k : Key E D) :
    emb t i = emb u k ↔ t=u ∧ i=k := by
  constructor
  · exact emb_injective
  rintro ⟨rfl,rfl⟩
  rfl

/-- All original columns remain usable in a lift, independent of their costs. -/
theorem integer_real_lift (s : Sheet) (H : Finset s.a.ID) (hf : s.a.graph.serves H) :
    ∃ z : Values s.a.ID s.a.Name, (∀ e, z (.original e) = if e ∈ H then 1 else 0) ∧
    RealHolds (Spar.compressed s).rows (fun i => (z i : ℝ)) ∧
    (Spar.compressed s).minimize.real (fun i => (z i : ℝ)) =
      (∑ e ∈ H, s.a.graph.cost e : ℚ) := by
  obtain ⟨z,hx,hz,hr⟩ := (guarantee s).1.lift_integer H hf
  exact ⟨z,congrFun hx,(Spar.rat_iff_real _ _).mp hz,
    ((Spar.compressed s).minimize.coerce z).trans (congrArg (fun q : ℚ => (q:ℝ)) hr)⟩

def freeEdge : Sheet := ⟨3,⟨[⟨0,1,0,0⟩],[(0,1),(1,0),(0,0)]⟩⟩
def separating : Fin 3 → Bit := fun u => if u.val=0 then 1 else 0

/-- One free physical edge, forward and reverse demands, a self demand, plus
a third isolated vertex. Every real point has original capacity exactly one. -/
theorem free_bridge (z : Key freeEdge.a.ID freeEdge.a.Name → ℝ)
    (hz : RealHolds (Spar.compressed freeEdge).rows z) :
    freeEdge.a.graph.cost (0:Fin 1)=0 ∧ z (.original (0:Fin 1))=1 := by
  have hc := ((guarantee freeEdge).1.original_cuts z hz).1
  have hs : freeEdge.a.graph.sig separating ≠ 0 := by
    intro h
    have v := congrFun h (0 : Fin 3)
    change (1:Bit)-(0:Bit) = 0 at v
    norm_num at v
  have h := hc.2 separating hs
  change 1 ≤ ∑ e : Fin 1, (freeEdge.a.graph.cap separating e : ℝ) * z (.original e) at h
  rw [Fin.sum_univ_one] at h
  have cap : freeEdge.a.graph.cap separating (0:Fin 1) = 1 := by decide +kernel
  rw [cap,Rat.cast_one,one_mul] at h
  exact ⟨by decide +kernel,le_antisymm (hc.1 (0:Fin 1)).2 h⟩

def barren (n : ℕ) : Sheet := ⟨n,⟨[],[]⟩⟩
def blocked : Sheet := ⟨2,⟨[],[(0,1)]⟩⟩

/-- All unused ambient sizes (even zero) and a disconnected named demand.
The same sparse matrix and solver give distinguishable acceptance/rejection. -/
theorem no_edges_cases (n : ℕ) :
    App.concrete (barren n)=some ∅ ∧
    App.concrete blocked=none ∧ (realCosts (Spar.compressed blocked))=∅ := by
  have ok : (barren n).a.graph.serves ∅ := fun d => Fin.elim0 d
  have none_false : App.concrete (barren n) ≠ none := by
    intro h
    exact ((guarantee (barren n)).2.1.mp h) ⟨∅,ok⟩
  have yes : App.concrete (barren n)=some ∅ := by
    cases hh : App.concrete (barren n) with
    | none => exact False.elim (none_false hh)
    | some S =>
      have he : S = ∅ := eq_empty_of_forall_notMem fun e => Fin.elim0 e
      rw [he]
  have no : ¬ ∃ H, blocked.a.graph.serves H := by
    rintro ⟨H,h⟩
    let l : Fin 2 → Bit := fun v => if v.val=0 then 1 else 0
    have hc : blocked.a.graph.closed H l := fun e => Fin.elim0 e
    have hh := blocked.a.graph.walk_const (h (0:Fin 1)) hc
    change (1 : Bit) = 0 at hh
    norm_num at hh
  exact ⟨yes,(guarantee blocked).2.1.mpr no,
    Set.not_nonempty_iff_eq_empty.mp (fun h => no ((guarantee blocked).1.feasible.mp h))⟩

end
end IndependentSFBoundaries
#print axioms IndependentSFBoundaries.real_signed_rows
#print axioms IndependentSFBoundaries.integer_real_lift
#print axioms IndependentSFBoundaries.free_bridge
#print axioms IndependentSFBoundaries.no_edges_cases

#print axioms IndependentSFBoundaries.real_input_support
#print axioms IndependentSFBoundaries.separate_slot_columns
