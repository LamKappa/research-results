import Word3.RankTrace

/-!
The correction-count interface sees the original D labels and the tail
prefix, not a newly chosen high labeling. Rows are prepended in this
implementation, so the D block is the suffix of the final low array.
-/

namespace Word3.Rank
open Finset
variable {A E : Type} {p d h l t ell k : ℕ} [Fact p.Prime]

def tailMap (l t : ℕ) (P : Plan p d h (l+t)) : Dig p d →ₗ[ZMod p] Dig p t :=
  LinearMap.pi fun i => (LinearMap.proj ⟨i.val,by omega⟩).comp P.low

def middleMap (l t : ℕ) (P : Plan p d h (l+t)) : Dig p d →ₗ[ZMod p] Dig p l :=
  LinearMap.pi fun i => (LinearMap.proj ⟨t+i.val,by omega⟩).comp P.low

theorem tail_step (P : Plan p d h (l+t)) (r : Row p d) (w : Dig p d) :
    tailMap l (t+1) (P.lowStep r) w = 0 ↔ tailMap l t P w = 0 ∧ r w = 0 := by
  have step : tailMap l (t+1) (P.lowStep r) = Plan.prepend (tailMap l t P) r := by
    apply LinearMap.ext
    intro v
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change (Fin.cons (r v) (P.low v) : Dig p (l+t+1)) (Fin.succ (⟨i.val,by omega⟩ : Fin (l+t))) = _
      rw [Fin.cons_succ]
      rfl
  rw [step]
  simpa using Plan.prepend_eq (tailMap l t P) r w 0

theorem middle_step (P : Plan p d h (l+t)) (r : Row p d) :
    middleMap l (t+1) (P.lowStep r) = middleMap l t P := by
  apply LinearMap.ext
  intro v
  funext i
  change (Fin.cons (r v) (P.low v) : Dig p (l+t+1)) (⟨t+1+i.val,by omega⟩ : Fin (l+t+1)) = _
  have he : (⟨t+1+i.val,by omega⟩ : Fin (l+t+1)) =
      Fin.succ (⟨t+i.val,by omega⟩ : Fin (l+t)) := Fin.ext (by simp;omega)
  rw [he,Fin.cons_succ]
  rfl

namespace Returns

def restrict (S : Returns E p d ell) (J : Dig p d →ₗ[ZMod p] Dig p t) :
    Returns E p d ell := {S with items := S.items.filter fun i => J (S.w i) = 0}

theorem restrict_step (S : Returns E p d ell) (P : Plan p d h (l+t)) (r : Row p d) :
    (S.restrict (tailMap l t P)).trial r =
      S.restrict (tailMap l (t+1) (P.lowStep r)) := by
  unfold restrict trial retained
  simp only [filter_filter,tail_step]

theorem valid_from_mismatch {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (S : Returns E p d ell) (positive : ∀ i ∈ S.items, 0 < (S.level i).val)
    (block : E → Dig p d →ₗ[ZMod p] V) (x y z : E → Dig p d)
    (res : ∀ i ∈ S.items, S.w i = x i + y i - z i)
    (different : ∀ i ∈ S.items, block i (x i) + block i (y i) ≠ block i (z i)) :
    S.Valid := by
  refine ⟨?_,positive⟩
  intro i hi hw
  have he := congrArg (block i) hw
  rw [res i hi,map_sub,map_add,map_zero,sub_eq_zero] at he
  exact different i hi he

end Returns

namespace Data
variable [DecidableEq A] (D : Data A p d)

theorem middle_high (k h l : ℕ) : (D.middle k h l).high = (D.leading k h).high := by
  induction l with
  | zero => rfl
  | succ l ih => exact ih

theorem finish_nested (S : Returns E p d ell) (k h l t : ℕ) :
    let Q := D.finish k h l S t
    Q.1.high = (D.leading k h).high ∧
      middleMap l t Q.1 = (D.middle k h l).low ∧
      Q.2 = S.restrict (tailMap l t Q.1) := by
  induction t with
  | zero =>
    refine ⟨D.middle_high _ _ _,?_,?_⟩
    · apply LinearMap.ext
      intro v
      funext i
      change (D.middle k h l).low v ⟨0+i.val,by omega⟩ = _
      simp
    · have hh (v : Dig p d) : tailMap l 0 (D.middle k h l) v = 0 := Subsingleton.elim _ _
      simp [finish,Returns.restrict,hh]
  | succ t ih =>
    dsimp only at ih ⊢
    obtain ⟨ha,hb,hc⟩ := ih
    rw [finish]
    let Q := D.finish k h l S t
    let r := chooseRow p d (2*k) (D.tailChecks Q.1 Q.2 k)
    refine ⟨ha,(middle_step Q.1 r).trans hb,?_⟩
    change Q.2.trial r = S.restrict (tailMap l (t+1) (Q.1.lowStep r))
    exact (congrArg (fun U => Returns.trial U r) hc).trans (S.restrict_step Q.1 r)

theorem count_trial (S : Returns E p d ell) (k h l t : ℕ) (r : Row p d) (j : Fin (ell+1)) :
    let Q := D.finish k h l S t
    (Q.2.trial r).count j =
      (S.restrict (tailMap l (t+1) (Q.1.lowStep r))).count j := by
  dsimp only
  rw [(D.finish_nested S k h l t).2.2,Returns.restrict_step]

end Data
end Word3.Rank
