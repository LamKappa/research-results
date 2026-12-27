import Candidate.LinearProgram

namespace OnlineRTSP.Polytope

abbrev SelectRule (I : Type) := Rat → Vec I → Option (Plane I)

variable {I : Type} {l : List I} {B K D : Nat} {P : List (Plane I)}
    {spec : SelectRule I}

def CorrectRule (l : List I) (P : List (Plane I)) (B : Nat) (sep : SelectRule I) :=
  ∀ eps : Rat, 0 < eps → selects l P B eps (sep eps)

def withPlane (l : List I) (a : Plane I) (sep : SelectRule I) : SelectRule I :=
  fun eps x => if (a.limit:Rat)+eps < value l x a then some a else sep eps x

theorem extend_rule (ok : CorrectRule l P B spec) (a : Plane I) :
    CorrectRule l (face a P) B (withPlane l a spec) := by
  intro eps pos x valid
  unfold withPlane
  have previous := ok eps pos x valid
  by_cases high : (a.limit:Rat)+eps < value l x a
  · rw [ite_eq_left high]
    exact ⟨.head _,high⟩
  · rw [ite_eq_right high]
    cases h : spec eps x with
    | none =>
      rw [h] at previous
      intro b m
      rcases List.mem_cons.mp m with rfl|m
      · exact Rat.not_lt.mp high
      · exact previous b m
    | some b =>
      rw [h] at previous
      exact ⟨.tail _ previous.1,previous.2⟩

variable [DecidableEq I] (pool : List I) (base : I)

def inspect (l : List I) (B K : Nat) (sep : SelectRule I) :=
  yes pool l base B K (sep (separationUnit l.length K))

theorem same_test (full : ∀ i, i ∈ pool) (nd : l.Nodup) (seed : base ∈ l)
    (ok : CorrectRule l P B spec) (size : modest l K P) (positive : 0 < K) :
    inspect pool base l B K spec=check pool l base B K P := by
  rw [Bool.eq_iff_iff,inspect,yes_iff full nd seed size positive
      (ok _ (separation_range _ _).1),check_iff full nd seed size positive]

def objectiveTest (l : List I) (B K D : Nat) (spec : SelectRule I) (w : I → Nat) (j : Nat) :=
  inspect pool base l B (rowSize l K w (grid D))
    (withPlane l (priceRow w (grid D) j) spec)

def implicitValue (l : List I) (B K : Nat) (spec : SelectRule I) (w : I → Nat) :=
  let D := gridBound l.length K
  let H := objectiveBound l B w
  extractNumber D H (binaryMin (objectiveTest pool base l B K D spec w) (grid D*H))

theorem rule_optimum (full : ∀ i, i ∈ pool) (nd : l.Nodup) (seed : base ∈ l)
    (ok : CorrectRule l P B spec) (size : modest l K P) (positive : 0 < K)
    (existsPoint : Substantial l B P) (w : I → Nat) :
    let t := implicitValue pool base l B K spec w
    (∃ z, valid l (boxed l B P) z ∧ result l w z=t) ∧
      ∀ x, valid l (boxed l B P) x → t ≤ result l w x := by
  have eq (D : Nat) : objectiveTest pool base l B K D spec w =
      searchPlane pool l base B K D P w := by
    funext j
    exact same_test pool base full nd seed (extend_rule ok _)
      (row_bounded w _ _ size) (by unfold rowSize;omega)
  have b := initial_restriction B existsPoint size positive
  obtain ⟨⟨z,h,_,q⟩,k⟩ := exact_minimum full nd seed size positive w existsPoint b.bound
  simp only [implicitValue,eq]
  exact ⟨⟨z,h,q⟩,k⟩

end OnlineRTSP.Polytope
