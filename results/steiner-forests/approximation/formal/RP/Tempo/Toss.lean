import RP.Tempo.FairBits
namespace Tempo.Source
open QCode Finset R85 R85.Input Stack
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
  have hb := ((Sheet.uniform m).trans (Sheet.given m).seedCount.small).pull toSheet
  let c := room m false+room m true
  have ht := hb.mul (Small.const _ (4+2*c))
  apply (((Small.const _ 4).add ((Small.const _ 2).mul hs)).add ht).mono
  intro p
  refine (m.upper p.supply (word p.stream)).trans (Nat.add_le_add_left ?_ _)
  have he (b : Bool) (_ : b ∈ p.stream) : room m b≤c := by cases b <;> unfold c <;> omega
  have hu := room.total m he
  rw [p.correct] at hu
  exact hu

theorem supplied (m : Scale) :
    Given m input (fun p => p.a.core) := by
  have he : Refines m Sheet.supply input toSheet :=
    Fast.left (z:=fun p => word p.stream) (Fast.self ..)
  exact (Sheet.given m).via he

theorem coins (m : Scale) : Ready m input stream :=
  Fast.right (y:=fun p => p.supply) (Fast.self ..)

theorem timed :
    Resource (fun p : Toss => p.count) (fun p => p.bits) input output :=
  by_word (s:=fun p => p.charge) size
    (fun m => ((supplied m).sample (coins m).readBits).use)

def seeded (p : Sheet) (j : Fin (2^Sparse.bits p.a)) : Toss :=
  ⟨p,(allSeeds (Sparse.bits p.a) j).val,(allSeeds (Sparse.bits p.a) j).property⟩

theorem requested (p : Sheet) (j : Fin (2^Sparse.bits p.a)) :
    (seeded p j).answer=Sparse.draw p.a j.val :=
  congrArg (Sparse.draw p.a) (little j.isLt)

theorem expected (p : Sheet) (h : p.a.graph.possible) :
    (∑ j : Fin (2^Sparse.bits p.a),p.a.graph.bill (((seeded p j).answer).getD ∅)) ≤
      ((2^Sparse.bits p.a:ℕ):ℚ) * ((3377/2000)*p.a.graph.opt ∅) := by
  simp only [requested]
  exact Sparse.expected _ h

theorem sample :
    ∃ b : Cmd, ∃ k : ℕ, ∀ p : Sheet,
      (∀ j : Fin (2^Sparse.bits p.a),
        let t := seeded p j
        Complete b (encode t.input) (encode (word (Sparse.draw p.a j.val)))
          (min ((p.bits+2)^k) (((encode t.input).length+2)^k)) ∧
        (∀ Z : Option (Finset p.a.ID),∀ n,
          Complete b (encode t.input) (encode (word Z)) n → Z=Sparse.draw p.a j.val) ∧
        (if p.a.graph.possible then
          ∃ F,Sparse.draw p.a j.val=some F ∧ p.a.graph.serves F ∧ p.a.graph.forest F
         else Sparse.draw p.a j.val=none)) ∧
      (p.a.graph.possible →
        (∑ j : Fin (2^Sparse.bits p.a),p.a.graph.bill ((Sparse.draw p.a j.val).getD ∅)) ≤
          ((2^Sparse.bits p.a:ℕ):ℚ)*((3377/2000)*p.a.graph.opt ∅)) := by
  obtain ⟨c,k,hc⟩ := timed.binary
  refine ⟨c,k,fun p => ⟨?_,Sparse.expected _⟩⟩
  intro j t
  have ht := hc (seeded p j)
  unfold output at ht
  rw [requested] at ht
  refine ⟨ht,?_,?_⟩
  · intro Z n hz
    exact QCode.sep (Bin.inj_wire (single_output hz ht))
  split
  next h => exact Sparse.always _ h _
  next h => exact (Sparse.impossible _ h).2.1 _

end Toss
end
end Tempo.Source
