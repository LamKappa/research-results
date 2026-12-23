import Candidate.UndoReach
namespace OnlineRTSP.Branch
open Network
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable [DecidableEq V] {q : Rat}


omit [DecidableEq V] in
theorem free_cost (vs : List V) (w : Edge V → Rat) :
    sumOn (freeArcs vs w) w=0 := by
  conv => rhs;rw [← all_zero (freeArcs vs w)]
  exact sumOn_congr _ (fun _ m => (free_iff.mp m).2)

theorem Opened.charge_back (a : Opened vs roots u w q) (cost : Nonnegative vs w)
    (loc : Local vs g) (late : List V) :
    sumOn (restore vs u roots late g (freeArcs vs w)) w ≤ sumOn g (deduct w u q)+q := by
  have k := a.reduce cost
  rw [restore,sum_append,sum_append,free_cost,Rat.zero_add,unaltered w u q]
  cases v : preferred vs u roots late g (freeArcs vs w) with
  | none =>
    have p := a.pos
    have h : sumOn (untouched u g) (deduct w u q) ≤ sumOn g (deduct w u q) :=
      subgraph_cost k loc (List.filter_sublist ..)
    change 0+_ ≤ _;grind
  | some e =>
    obtain ⟨m,b⟩ := pair_info v
    have h := one_incoming k loc m b
    rw [deduct,ite_eq_left b] at h
    change (w e+0)+_ ≤ _;grind

theorem bounded_restore (vs u roots late : List V) (g h : Graph V) :
    (restore vs u roots late g h).length ≤ g.length+h.length+1 := by
  rw [restore,List.length_append,List.length_append]
  have q : (untouched u g).length ≤ g.length := List.length_filter_le ..
  cases preferred vs u roots late g h <;> simp only [Option.toList,List.length_nil,List.length_cons] <;> omega

end OnlineRTSP.Branch
