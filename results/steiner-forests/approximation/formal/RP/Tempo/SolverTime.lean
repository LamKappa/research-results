import RP.Tempo.FinishRun
namespace Tempo.Source.Sheet
open QCode R85 R85.Input Stack
noncomputable section

def answer (p : Sheet) := Sparse.solve p.a
def output (p : Sheet) := word p.answer

theorem read_unique : Function.Injective (fun p : Sheet => encode p.supply) :=
  fun _ _ e => same (Bin.inj_wire e)

theorem run (m : Scale) : Ready m supply answer := (given m).solve
theorem time : Resource count bits supply output := efficient run

theorem sound (p : Sheet) : p.a.graph.returned p.answer (3377/2000) := by
  by_cases h : p.a.graph.possible
  · obtain ⟨H,he,ha,hf,hc⟩ := Sparse.approximation p.a h
    rw [answer,he,Net.returned]
    refine ⟨ha,hf,hc,?_⟩
    intro h₀
    obtain ⟨Q,hq,_,hfree⟩ := Sparse.zero p.a h h₀
    rw [Option.some.inj (he.symm.trans hq)]
    exact hfree
  rw [answer,(Sparse.impossible p.a h).1,Net.returned]
  exact (Sparse.impossible p.a h).2.2.2

/-- For every finite multigraph encoded by two explicit lists. Input,
vertex and edge counts, weights, and demands all come after both programs. -/
theorem deterministic :
    ∃ r : Tempo.Program, ∃ b : Cmd, ∃ u k : ℕ, ∀ p : Sheet,
      let H := p.answer
      (r.run .cells p.supply).1=word H ∧
      (r.run .cells p.supply).2 ≤ (p.a.edges.length+p.a.needs.length+2)^u ∧
      Complete b (encode p.supply) (encode (word H))
        (min ((p.bits+2)^k) (((encode p.supply).length+2)^k)) ∧
      (∀ Z : Option (Finset p.a.ID), ∀ t,
        Complete b (encode p.supply) (encode (word Z)) t → Z=H) ∧
      match H with
      | none => ¬∃ F, ∀ d : p.a.Name,
          p.a.graph.walk F (p.a.needs.get d).1 (p.a.needs.get d).2
      | some F =>
         (∀ d : p.a.Name, p.a.graph.walk F (p.a.needs.get d).1 (p.a.needs.get d).2) ∧
         p.a.graph.forest F ∧
         p.a.graph.bill F ≤ (3377/2000)*p.a.graph.opt ∅ ∧
         (p.a.graph.opt ∅=0 → p.a.graph.bill F=0) := by
  obtain ⟨c,u,hc⟩ := time.rational
  obtain ⟨b,k,hb⟩ := time.binary
  refine ⟨c,b,u,k,fun p => ⟨(hc p).1,(hc p).2,hb p,?_,?_⟩⟩
  · intro Z t h
    exact QCode.sep (Bin.inj_wire (single_output h (hb p)))
  have hs := sound p
  unfold Net.returned at hs
  cases e : p.answer <;> rw [e] at hs <;> exact hs

end
end Tempo.Source.Sheet
