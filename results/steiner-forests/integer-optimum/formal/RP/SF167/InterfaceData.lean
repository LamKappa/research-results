import RP.SF167.SyncBoth
import RP.SF167.PrintLP
namespace Tempo.Source.Sheet
open QCode R67 R67.Input Stack
noncomputable section

def answer (p : Sheet) := Sparse.solve p.a
def output (p : Sheet) := word p.answer

theorem read_unique : Function.Injective (fun p : Sheet => encode p.supply) :=
  fun _ _ e => same (Bin.inj_wire e)


def matrix (p : Sheet) := Sparse.program p.a
def labels (p : Sheet) := Write.table p.matrix
theorem sound (p : Sheet) : p.a.graph.returned p.answer (33567/20000) := by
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


end
end Tempo.Source.Sheet
namespace Tempo.Source
open QCode Finset R67 R67.Input Stack
noncomputable section

structure Toss extends Sheet where
  stream : List Bool
  correct : stream.length=Sparse.bits a

namespace Toss

def input (p : Toss) := pair p.supply (word p.stream)
def answer (p : Toss) := Sparse.draw p.a (Bin.decode p.stream)
def output (p : Toss) := word p.answer

theorem unique : Function.Injective (fun p : Toss => encode p.input) := by
  rintro ⟨p,x,hx⟩ ⟨q,y,hy⟩ e
  have h : pair p.supply (word x)=pair q.supply (word y) := Bin.inj_wire e
  have hp := congrArg Tempo.first h
  rw [first_pair,first_pair] at hp
  obtain rfl := Sheet.same hp
  have hh := congrArg rest h
  rw [rest_pair,rest_pair] at hh
  obtain rfl := QCode.sep hh
  rfl

theorem size (m : Scale) :
    Small (fun p : Toss => p.charge m) (fun p => m.size p.input) := by
  have hs := (Sheet.uniform m).pull toSheet
  have hg := Joint.Source.from_word (I:=Sheet) (fun _ => m) (fun p => p.a)
  have hb := ((Sheet.uniform m).trans hg.seedCount.small).pull toSheet
  let c := room m false+room m true
  have ht := hb.mul (Small.const _ (4+2*c))
  apply (((Small.const _ 4).add ((Small.const _ 2).mul hs)).add ht).mono
  intro p
  refine (m.upper p.supply (word p.stream)).trans (Nat.add_le_add_left ?_ _)
  have he (b : Bool) (_ : b ∈ p.stream) : room m b≤c := by cases b <;> unfold c <;> omega
  have hu := room.total m he
  rw [p.correct] at hu
  exact hu


def seeded (p : Sheet) (j : Fin (2^Sparse.bits p.a)) : Toss :=
  ⟨p,(allSeeds (Sparse.bits p.a) j).val,(allSeeds (Sparse.bits p.a) j).property⟩

theorem requested (p : Sheet) (j : Fin (2^Sparse.bits p.a)) :
    (seeded p j).answer=Sparse.draw p.a j.val :=
  congrArg (Sparse.draw p.a) (little j.isLt)

theorem expected (p : Sheet) (h : p.a.graph.possible) :
    (∑ j : Fin (2^Sparse.bits p.a),p.a.graph.bill (((seeded p j).answer).getD ∅)) ≤
      ((2^Sparse.bits p.a:ℕ):ℚ) * ((33567/20000)*p.a.graph.opt ∅) := by
  simp only [requested]
  exact Sparse.expected _ h


end Toss
end
end Tempo.Source
namespace Tempo.Report
open R67 R67.Input QCode Stack Source
noncomputable section

def ExactMinima (p : Sheet) :=
  ∃ H x z, p.answer=some H ∧
    (∀ d : p.a.Name, p.a.graph.walk H (p.a.needs.get d).1 (p.a.needs.get d).2) ∧
    p.a.graph.forest H ∧ p.a.graph.Covers ∅ x ∧ R67.Matrix.holds p.matrix.rows z ∧
    IsLeast (Solver.cutValues p.a.graph) (p.a.graph.value x:ℝ) ∧
    IsLeast (R67.Matrix.realCosts p.matrix) ((p.matrix.minimize.eval z):ℝ) ∧
    p.a.graph.value x ≤ p.matrix.minimize.eval z ∧
    p.matrix.minimize.eval z ≤ p.a.graph.opt ∅ ∧
    p.a.graph.opt ∅ ≤ p.a.graph.bill H ∧
    p.a.graph.bill H ≤ (33567/20000) * p.matrix.minimize.eval z

def quality (p : Sheet) : Prop :=
  p.a.graph.returned p.answer (33567/20000) ∧
  (∀ F,p.a.graph.serves F → ∃ z,R67.Matrix.original z=Net.paidBits F ∧
    R67.Matrix.holds p.matrix.rows z) ∧
  (if p.a.graph.possible then
    ExactMinima p ∧
    (∀ j,∃ F,Sparse.draw p.a j=some F ∧ p.a.graph.serves F ∧ p.a.graph.forest F) ∧
    (∑ j : Fin (2^Sparse.bits p.a),p.a.graph.bill ((Sparse.draw p.a j.val).getD ∅)) ≤
      ((2^Sparse.bits p.a:ℕ):ℚ)*((33567/20000)*p.a.graph.opt ∅) ∧
    (p.a.graph.opt ∅=0 →
      ∃ F,p.answer=some F ∧ (∀ j,Sparse.draw p.a j=some F) ∧ p.a.graph.bill F=0)
   else
     p.answer=none ∧ (∀ j,Sparse.draw p.a j=none) ∧ R67.Matrix.realCosts p.matrix=∅ ∧
     ¬∃ F,p.a.graph.serves F)

theorem correct (p : Sheet) : quality p := by
  refine ⟨p.sound,fun _ h => Sparse.valid_for_all _ h,?_⟩
  split
  next h => exact ⟨Sparse.optimal_values _ h,Sparse.always _ h,Sparse.expected _ h,Sparse.zero _ h⟩
  next h => exact Sparse.impossible _ h


end
end Tempo.Report
