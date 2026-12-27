import Candidate.Offline2087.Isolate

namespace Offline2087.LP
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Polytope

variable {I : Type} [DecidableEq I] (pool : List I) (seed : I)
    (l : List I) (B K : Nat) (sep : SelectRule I)

def entry (v : I) :=
  let D := gridBound l.length K
  implicitValue pool seed l B K sep (refineAt l B D v) -
    (unit B D:Rat)*implicitValue pool seed l B K sep (key l B D)

def recover : Option (Stored.Table I Rat) :=
  if inspect pool seed l B K sep then some (Stored.save l (entry pool seed l B K sep)) else none

variable {pool seed l B K sep} {P : List (Plane I)}

structure Conditions (pool l : List I) (seed : I) (B K : Nat)
    (P : List (Plane I)) (sep : SelectRule I) : Prop where
  full : ∀ i, i ∈ pool
  clean : l.Nodup
  start : seed ∈ l
  correct : CorrectRule l P B sep
  coeffs : modest l K P
  positive : 0<K

namespace Conditions

theorem optimum (u : Conditions pool l seed B K P sep)
    (q : Substantial l B P) (w : I → Nat) :
    ∃ x, valid l (boxed l B P) x ∧ isolated l (boxed l B P) x ∧
      result l w x = implicitValue pool seed l B K sep w ∧
      ∀ z, valid l (boxed l B P) z → result l w x ≤ result l w z := by
  obtain ⟨⟨x,v,e⟩,min⟩ := rule_optimum pool seed u.full u.clean u.start
    u.correct u.coeffs u.positive q w
  obtain ⟨z,a,p,b⟩ := dominant_vertex (within_box u.clean B P) v (Join.cents w)
  change result l w z ≤ result l w x at b
  have h : result l w z ≤ implicitValue pool seed l B K sep w :=
    Rat.le_trans b (by rw [e];exact Rat.le_refl)
  exact ⟨_,a,p,Rat.le_antisymm h (min z a),fun _ m => Rat.le_trans h (min _ m)⟩

theorem one_point (u : Conditions pool l seed B K P sep) (q : Substantial l B P) :
    let x := Stored.lookup 0 (Stored.save l (entry pool seed l B K sep))
    valid l (boxed l B P) x ∧ isolated l (boxed l B P) x := by
  let D := gridBound l.length K
  let f := key l B D
  have width : basic l (boxed l B P) D :=
    (initial_restriction B q u.coeffs u.positive).bound
  obtain ⟨x,h,p,e,m⟩ := u.optimum q f
  have eq (i : I) (mem : i ∈ l) :
      Stored.lookup 0 (Stored.save l (entry pool seed l B K sep)) i=x i := by
    obtain ⟨y,t,w,k,s⟩ := u.optimum q (refineAt l B D i)
    have same := smaller l u.clean width h p t w (m y t) mem (s x h)
    have value := vertex_unique u.clean width h p t w same i mem
    rw [Stored.saved _ mem]
    change implicitValue pool seed l B K sep (refineAt l B D i) -
      (unit B D:Rat)*implicitValue pool seed l B K sep f = _
    rw [←k,←e,refine_value _ u.clean _ mem,←value,←same]
    unfold f;grind
  constructor
  · intro a k;rw [value,dot_right_eq eq];exact h a k
  · intro r v
    apply p
    intro a k g
    exact v a k (by rw [value,dot_right_eq eq];exact g)

theorem decision (u : Conditions pool l seed B K P sep) :
    inspect pool seed l B K sep=true ↔ Substantial l B P := by
  rw [same_test pool seed u.full u.clean u.start u.correct u.coeffs u.positive]
  exact check_iff u.full u.clean u.start u.coeffs u.positive

theorem solves (u : Conditions pool l seed B K P sep) :
    match recover pool seed l B K sep with
    | none => ¬Substantial l B P
    | some ans => valid l (boxed l B P) (Stored.lookup 0 ans) ∧
                  isolated l (boxed l B P) (Stored.lookup 0 ans) := by
  by_cases h : inspect pool seed l B K sep=true
  · rw [recover,ite_eq_left h];exact u.one_point (u.decision.mp h)
  · rw [recover,ite_eq_right h];exact fun ok => h (u.decision.mpr ok)
end Conditions

end Offline2087.LP
