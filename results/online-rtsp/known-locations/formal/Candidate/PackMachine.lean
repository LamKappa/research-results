import Candidate.TwoPrograms
namespace OnlineRTSP.Bit
open Stack
variable {I : Type} {n : I → Nat} {s : I → Expr}

theorem raw_tree {v : I → Bits}
    (h : PT n s (fun i => bitsTree (v i))) :
    ∃ (vm : Machine) (q : Poly), ∀ i, ∃ steps,
      vm.Sends (pack (s i)) steps (v i) ∧ steps ≤ q.atN (n i) := by
  obtain ⟨d,p,h⟩ := h
  refine ⟨emit (.seq d finalWrite),12*p+4,fun i => ?_⟩
  obtain ⟨t,z,b⟩ := h i
  have m := z [] [] [] [] []
  simp only [List.append_nil] at m
  have r : Steps (.seq d finalWrite) (initStore (pack (s i))) (t+(1+(writeCost (v i)+unwindTime true (v i))))
      ⟨[],[],[],[],v i⟩ := .seq m (output_bits _)
  refine ⟨_,emit_sends r,?_⟩
  have := write_bound (v i);have := unwind_bound true (v i);have := (tree_width (v i)).1
  change _ ≤ 12*p.atN (n i)+4
  dsimp only at b;omega

theorem Calc.machine {A : I → Type} [∀ i, Codec (A i)] {v : ∀ i, A i} (h : Calc n s v) :
    ∃ (vm : Machine) (q : Poly), ∀ i, ∃ steps,
      vm.Sends (pack (s i)) steps (pack (encode (v i))) ∧ steps ≤ q.atN (n i) :=
  raw_tree (v:=fun i => pack (encode (v i))) h.code.serial

theorem Calc.identity {A : I → Type} [∀ i, Codec (A i)] (a : ∀ i, A i) :
    Calc (fun i => width (a i)) (fun i => encode (a i)) a :=
  PT.id (Bounded.base _)

end OnlineRTSP.Bit
