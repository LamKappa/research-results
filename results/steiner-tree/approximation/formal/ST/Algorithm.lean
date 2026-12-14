import ST.Closed
/-! Functional theorem of the algorithm. One output contains
a tree on original edge IDs and has both the LP and OPT guarantees. -/
namespace ST
open KSum Physical BT Structure

def horizon : ℕ := 1000000
def ports : ℕ := 2^(horizon+1)
abbrev Alphabet := Fin ports

theorem enough : 2^(horizon+1) ≤ Fintype.card Alphabet := by
  rw [Fintype.card_fin];exact le_rfl

theorem at_least_two {n : ℕ} {Q : Type} [Fintype Q] (h : 2^(n+1) ≤ Fintype.card Q) :
    2 ≤ Fintype.card Q := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤n+1)).trans h

namespace Problem
variable {V E Q : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Enc V] [Enc E] {g : Problem V E}

noncomputable def solve (g : Problem V E) (Q : Type) [DecidableEq Q] [Fintype Q] :
    Option (List E) :=
  if g.terms.card ≤ 1 then some []
  else if (Decode.recover g.graph g.terms 1 g.es).isSome then
    Decode.recover g.graph g.terms 1 (canonical (opened (g.result Q)))
  else none

omit [Enc V] [Enc E] [Fintype V] in
theorem detects (h : g.Good) (nt : g.terms.Nonempty) :
    (Decode.recover g.graph g.terms 1 g.es).isSome ↔
    ∃ F, spans g.graph F g.terms := by
  rw [Option.isSome_iff_ne_none,ne_eq,Decode.recover_none_iff,not_not]
  exact ⟨fun ⟨X,_,p⟩ => ⟨X,(quota_one nt).mp p⟩,
    fun ⟨X,p⟩ => ⟨X,fun i _ => List.mem_toFinset.mpr (h.all i),(quota_one nt).mpr p⟩⟩

variable [Fintype Q] [DecidableEq Q] [Fintype E]

theorem success (h : g.Good) (nt : 2≤g.terms.card)
    (has : (Decode.recover g.graph g.terms 1 g.es).isSome)
    (cap : 2^(horizon+1) ≤ Fintype.card Q) :
    ∃ l, g.solve Q=some l ∧ l.Nodup ∧ Guaranteed g.graph g.terms g.price l.toFinset := by
  have n := Finset.card_pos.mp (show 0<g.terms.card by omega)
  obtain ⟨X,c⟩ := (detects h n).mp has
  obtain ⟨O,ho⟩ := optimal_exists g.graph g.price
    (show ∃ F, Forest g.graph F ∧ Quota g.graph F g.terms 1 from by
      obtain ⟨F,_,s⟩ := prune g.graph g.terms 1 ((quota_one n).mpr c)
      exact ⟨F,s.1,s.2.1⟩)
  obtain ⟨ready,halt⟩ := stop h nt ho (at_least_two cap)
  obtain ⟨w,pay,locality⟩ := closed h n ready halt cap
  obtain ⟨l,eq,nd,tree,low⟩ := ready.output h nt
  rw [solve,ite_eq_right (by omega : ¬ g.terms.card ≤ 1),ite_eq_left has]
  exact ⟨l,eq,nd,finish_at_stop h.nonneg nt (ready.tree n) ready.inside ready.2.2.1
    locality pay tree low⟩

theorem correct (h : g.Good) (cap : 2^(horizon+1) ≤ Fintype.card Q) :
    (g.solve Q=none ∧ ¬∃ F, spans g.graph F g.terms) ∨
    ∃ l, g.solve Q=some l ∧ l.Nodup ∧ Guaranteed g.graph g.terms g.price l.toFinset := by
  by_cases tiny : g.terms.card ≤ 1
  · right
    exact ⟨[],by rw [solve,ite_eq_left tiny],List.nodup_nil,small_guarantee h.nonneg tiny⟩
  have nt := Finset.card_pos.mp (show 0<g.terms.card by omega)
  by_cases ok : (Decode.recover g.graph g.terms 1 g.es).isSome
  · exact .inr (success h (by omega) ok cap)
  exact .inl ⟨by rw [solve,ite_eq_right tiny,ite_eq_right ok],mt (detects h nt).mpr ok⟩

theorem algorithm (h : g.Good) :
    (g.solve Alphabet=none ∧ ¬∃ F, spans g.graph F g.terms) ∨
    ∃ l, g.solve Alphabet=some l ∧ l.Nodup ∧ Guaranteed g.graph g.terms g.price l.toFinset :=
  correct h enough

end Problem
end ST
