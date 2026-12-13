import KSum.Output

/-!
# k-Sum-of-Steiner

The main statements are k1 and k2. K1 concerns the outputs of the
executable rational search on the encoded input. The proof of K2 uses
a separate potential minimizer. Neither statement asserts a time bound.
-/

namespace KSum

open Readback (bought terminals prices value weight)

/-- K1. Read the edges, chain of partitions and dual value from one run.
    The comparison uses the sum over the actual purchased edge IDs. -/
theorem k1 (g : Wire.Instance) (hw : Wire.wellFormed g) :
    let G := Wire.graph g
    let T := terminals g
    let k := Wire.quota g
    let c := prices g
    let ε := (Wire.epsNum g : ℝ) / Wire.epsDen g
    let out := Wire.machine (Wire.input.put g)
    (out = [false] ∧ ¬ ∃ F, solution G T k F) ∨
    ∃ (payload : Wire.Tape) (A : Wire.Answer),
      out = true :: payload ∧ Wire.answerCodec.get payload = some (A,[]) ∧
      let P := Readback.partition g A
      let y := fun i => (weight A i : ℝ)
      let D := (value g A : ℝ)
      let C := Physical.bill c (bought g A)
      (Readback.edges g A.1).map Fin.val = A.1 ∧ A.1.Nodup ∧
      solution G T k (bought g A) ∧
      (∀ r ∈ A.2.2, Readback.RowOK g r) ∧ A.2.2.length ≤ T.card - k ∧
      (∀ i j, i ≤ j → refines T (P i) (P j)) ∧
      dual G T k c Finset.univ P y ∧
      Wire.interpret A.2.1 = value g A ∧ D = dualValue T k Finset.univ P y ∧
      ∃ opt, IsLeast {z | ∃ F, solution G T k F ∧ Physical.bill c F = z} opt ∧
        D ≤ lp G T k c ∧ lp G T k c ≤ opt ∧ opt ≤ C ∧ C ≤ (Real.log 4 + ε) * D := by
  rcases EndToEnd.output g hw with ⟨hf,hn⟩ | ⟨payload,A,ho,hd,ha⟩
  · exact Or.inl ⟨hf,fun ⟨F,h⟩ => hn ⟨F,h.1,h.2.1⟩⟩
  have h := ha.data
  obtain ⟨F,hF,_,_,h₁,h₂,h₃,h₄,_⟩ := ha.optima
  have eq := Readback.cost_cast g A
  exact Or.inr ⟨payload,A,ho,hd,h.ids,h.distinct,
    minimal_solution _ _ _ h.forest h.quota h.minimal,h.rows,
    ha.count,ha.chain,ha.dual,ha.exactValue,Readback.value_dual h.rows,
    _,solution_value _ _ _ _ (EndToEnd.prices_nonneg g) hF,h₁,h₂,
    h₃.trans_eq eq,eq.symm.le.trans h₄⟩

/-- K2. The minimum physical cost is within log 4 of the attained
    minimum of the unrestricted capped partition LP, even at LP = 0. -/
theorem k2 {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (G : Network V E) (T : Finset V) (k : ℕ) (c : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (feasible : ∃ F, solution G T k F) :
    ∃ opt, IsLeast {z | ∃ F, solution G T k F ∧ Physical.bill c F = z} opt ∧
      IsLeast (values G T k c) (lp G T k c) ∧
      lp G T k c ≤ opt ∧ opt ≤ Real.log 4 * lp G T k c := by
  obtain ⟨F,hf,hq,_⟩ := feasible
  have ok : ∃ X, Physical.Forest G X ∧ Physical.Quota G X T k := ⟨F,hf,hq⟩
  obtain ⟨_,_,ho,_,_,_,hl,hu⟩ := minimum_gap G T k c hc ok
  exact ⟨_,solution_value G T k c hc ho,lp_minimum G T k c hc ok,hl,hu⟩

/-- The component test in the original graph, with k at most the number
    of distinct terminals. -/
theorem rejection (g : Wire.Instance) (hw : Wire.wellFormed g)
    (hk : Wire.quota g ≤ (terminals g).card) :
    Wire.machine (Wire.input.put g) = [false] ↔
      Wire.quota g < Decode.count (Wire.graph g) (terminals g) (Wire.edges g) := by
  rw [Readback.rejected_iff hw]
  constructor
  · intro h
    by_contra! hc
    obtain ⟨F,_,ok⟩ := Decode.recover_complete (Wire.graph g) _ _ _ hk
      ⟨_,hc,Decode.quota_count _ _ _⟩
    exact h ⟨F.toFinset,ok.forest,ok.quota⟩
  · rintro hc ⟨F,_,hq⟩
    have hs : F.toList.toFinset ⊆ (Wire.edges g).toFinset :=
      fun i _ => List.mem_toFinset.mpr (List.mem_finRange i)
    have eq := (Decode.quota_iff (Wire.graph g) (terminals g) F.toList (Wire.quota g)).mp
      (by rw [Finset.toList_toFinset]; exact hq)
    exact hc.not_ge ((Decode.count_antitone (Wire.graph g) (terminals g) hs).trans_eq eq)

theorem exact_output (g : Wire.Instance) (hw : Wire.wellFormed g) :
    let t := Wire.machine (Wire.input.put g)
    (t = [false] ∧ Readback.impossible g) ∨
    ∃ payload A, t = true :: payload ∧ Wire.answerCodec.get payload = some (A, []) ∧
      EndToEnd.Exact g A := by
  rcases EndToEnd.output g hw with hf | ⟨s,A,hs,hd,ha⟩
  · exact Or.inl hf
  · exact Or.inr ⟨s,A,hs,hd,EndToEnd.exact_cover g A ha⟩

end KSum

#print axioms KSum.k1
#print axioms KSum.k2
#print axioms KSum.rejection
#print axioms KSum.exact_output
#print axioms KSum.Representation.general
#print axioms KSum.Representation.solved
#print axioms KSum.Readback.decoded
#print axioms KSum.Readback.Verified.dual
#print axioms KSum.Readback.list_limits_iff
#print axioms KSum.partition_labels
#print axioms KSum.weak_duality
#print axioms KSum.minimum_gap
#print axioms KSum.Partition.clean_optimum
#print axioms KSum.EndToEnd.Exact.comparison
#print axioms KSum.Wire.machine
