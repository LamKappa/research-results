import Candidate.Repricing
namespace OnlineRTSP.Branch
open Network
variable {V : Type} {vs roots late targets rest u : List V} {g h k : Graph V}
    {x y z o : V} {e : Edge V} {w : Edge V → Rat}

variable [DecidableEq V] {q : Rat}


theorem exhausted (vs roots : List V) (w : Edge V → Rat) :
    (unreachable vs (freeArcs vs w) roots).isEmpty=true ↔ Delivers (freeArcs vs w) roots vs := by
  have c := free_local vs w
  constructor
  · intro empty x m
    apply Classical.byContradiction
    intro no
    have q := (absent c).mpr ⟨m,no⟩
    rw [List.isEmpty_iff.mp empty] at q;contradiction
  · intro done
    apply List.isEmpty_iff.mpr
    cases e : unreachable vs (freeArcs vs w) roots with
    | nil => rfl
    | cons a l =>
      have ⟨m,no⟩ := (absent c).mp (show a ∈ unreachable vs (freeArcs vs w) roots by
        rw [e];exact .head _)
      exact False.elim (no (done _ m))

theorem reduction (inPool : roots ⊆ vs) (root : o ∈ roots) (cost : Nonnegative vs w)
    (n : Nat) :
    let p := reduce vs roots o w n
    Charged vs roots w p ∧
    (Delivers (freeArcs vs p.1) roots vs ∨ debt vs p.1 + n ≤ debt vs w) := by
  induction n with
  | zero => exact ⟨Charged.start roots cost,.inr (Nat.le_refl _)⟩
  | succ n ih =>
    let p := reduce vs roots o w n
    obtain ⟨lev,progress⟩ := ih
    change Charged vs roots w p at lev
    change Delivers (freeArcs vs p.1) roots vs ∨ debt vs p.1 + n ≤ debt vs w at progress
    change Charged vs roots w (single vs roots o p) ∧ _
    cases e : (unreachable vs (freeArcs vs p.1) roots).isEmpty with
    | true =>
      have still : single vs roots o p=p := by simp [single,e]
      rw [show reduce vs roots o w (n+1)=single vs roots o p from rfl,still]
      exact ⟨lev,.inl ((exhausted ..).mp e)⟩
    | false =>
      have prev := progress.resolve_left (fun q => by rw [(exhausted ..).mpr q] at e;contradiction)
      let take := fee inPool root lev.sign (find_block (free_local _ _) e o)
      have done := lev.next take
      have m := take.progress lev.sign
      rw [show reduce vs roots o w (n+1)=single vs roots o p from rfl]
      simp only [single,e,Bool.false_eq_true,ite_false]
      exact ⟨done,.inr (by omega)⟩

theorem computed (inPool : roots ⊆ vs) (root : o ∈ roots) (cost : Nonnegative vs w) :
    let p := compute vs roots o w
    Charged vs roots w p ∧ Delivers (freeArcs vs p.1) roots vs := by
  let p := compute vs roots o w
  obtain ⟨h,z⟩ := reduction inPool root cost (complete vs).length
  refine ⟨h,?_⟩
  change Delivers (freeArcs vs p.1) roots vs
  cases t : (unreachable vs (freeArcs vs p.1) roots).isEmpty with
  | true => exact (exhausted ..).mp t
  | false =>
    have no : ¬ Delivers (freeArcs vs p.1) roots vs := by rw [←exhausted,t];decide
    have bound : debt vs w ≤ (complete vs).length := List.length_filter_le ..
    have cap : debt vs p.1+(complete vs).length ≤ debt vs w := z.resolve_left no
    have d := (fee inPool root h.sign (find_block (free_local _ _) t o)).progress h.sign
    change _<debt vs p.1 at d;omega

end OnlineRTSP.Branch
