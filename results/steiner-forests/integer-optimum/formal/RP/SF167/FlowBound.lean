import RP.SF167.MinimalChoice
import RP.SF167.SyncGraph
namespace R67.Closure
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {a : X → X → Prop} {w : X → ℚ}
variable {s : State X} {u v x y : X} {t n : ℕ}


open Tempo
variable {d : Chart} {m : Scale}
def controlled (d : Chart) (m : Scale) (s : State X) : Prop :=
  (∀ x,s.1 x≤top X) ∧ (∀ p,d.accepts m (s.2.1 p)) ∧ (∀ x,d.accepts m (s.2.2 x))

omit [Fintype X] [DecidableEq X] in
theorem tag_charge {z : ℚ} (h : d.covers m 1 z) (p : Prop) :
    d.covers m 1 (tag p z) := by
  unfold tag
  split
  · exact h
  exact Chart.covers.zero d m 1

theorem walk_cost (hs : controlled (d.grow t) m s) (k : ℕ) (ht : t+3≤k)
    (h : Legal a w s) [QCode X] :
    controlled (d.grow k) m (go a s) := by
  refine ⟨(descent h).1.limit,?_⟩
  have hf (e) := (hs.2.1 e).weaken (le_trans (Nat.le_add_right _ _) ht)
  have hv (u) := (hs.2.2 u).weaken (le_trans (Nat.le_add_right _ _) ht)
  rw [go]
  cases (active s).serial.head? with
  | none => exact ⟨hf,hv⟩
  | some x =>
    simp only
    cases (moves a s x).serial.head? with
    | none => exact ⟨hf,hv⟩
    | some y =>
      have he : (d.grow t).covers m 1 (amount a s x y) := by
        unfold amount
        split
        · exact (hs.2.2 x).one
        exact (hs.2.2 x).one.min (hs.2.1 (x,y)).one.neg
      refine ⟨fun p => ?_,fun u => ?_⟩
      · exact (((hs.2.1 p).one.add (tag_charge he (p=(x,y)))).sub
          (tag_charge he (p=(y,x)))).exportTo ht
      exact (((hs.2.2 u).one.sub (tag_charge he (u=x))).add (tag_charge he (u=y))).exportTo ht

theorem walk_bound [QCode X] (hw : ∀ x,d.accepts m (w x)) (a : X → X → Prop) {k : ℕ}
    (ht : t≤k) : controlled (d.grow (3*k)) m ((go a)^[t] (start w)) := by
  suffices hh : Legal a w ((go a)^[t] (start w)) ∧
      controlled (d.grow (3*t)) m ((go a)^[t] (start w)) from
    ⟨hh.2.1,fun p => (hh.2.2.1 p).weaken (Nat.mul_le_mul_left _ ht),
      fun x => (hh.2.2.2 x).weaken (Nat.mul_le_mul_left _ ht)⟩
  clear ht
  induction t with
  | zero =>
    exact ⟨initial a w,fun _ => Nat.zero_le _,fun _ => Chart.zero m (d.grow (3*0)),fun u => (hw u).raise _⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(descent ih.1).1,walk_cost ih.2 _ (by omega) ih.1⟩

end
end R67.Closure
