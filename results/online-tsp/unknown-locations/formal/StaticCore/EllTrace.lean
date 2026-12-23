import StaticCore.EllMove
namespace OnlineRTSP.Bit
open Stack Polytope
variable {D : Type} (l : List D) (r : Rat) (q : Separator D)

def hop (a : Ellipsoid D) : Option (Vec D) → Option (Ellipsoid D)
  | none => some a
  | some v => Polytope.cutStep l r a v

def stepE : Option (Ellipsoid D) → Option (Ellipsoid D)
  | none => none
  | some a => hop l r a (q a.center)

def inspectE (a : Ellipsoid D) := if (q a.center).isSome then none else some a.center

theorem stopped (k : Nat) (z : Option (Ellipsoid D)) (h : stepE l r q z=z) :
    repeatN (stepE l r q) z k=z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatN,ih,h]

theorem run_exact (a : Ellipsoid D) (k : Nat) :
    (repeatN (stepE l r q) (some a) k).bind (inspectE q) = iterate l r q (k+1) a := by
  induction k generalizing a with
  | zero =>
    rw [repeatN,iterate,Option.bind_some,inspectE]
    cases q a.center with
    | none => rfl
    | some v => dsimp only;cases Polytope.cutStep l r a v <;> rfl
  | succ k ih =>
    rw [repeat_succ,stepE,iterate]
    cases e : q a.center with
    | none =>
      have h : stepE l r q (some a)=some a := by rw [stepE,e];rfl
      rw [hop,stopped _ _ _ k _ h,Option.bind_some,inspectE,e];rfl
    | some v =>
      rw [hop]
      dsimp only
      cases Polytope.cutStep l r a v with
      | none => rw [stopped _ _ _ k none rfl];rfl
      | some b => exact ih b

theorem run_reached (init : Ellipsoid D) (k : Nat) {a : Ellipsoid D}
    (h : repeatN (stepE l r q) (some init) k=some a) :
    ∃ j, j ≤ k ∧ Reached l r q init j a := by
  induction k generalizing a with
  | zero =>
    have e : init=a := Option.some.inj h
    subst a;exact ⟨0,Nat.le_refl _,.start⟩
  | succ k ih =>
    rw [repeatN] at h
    cases e : repeatN (stepE l r q) (some init) k with
    | none => rw [e,stepE] at h;contradiction
    | some b =>
      obtain ⟨j,t,hist⟩ := ih e
      rw [e,stepE] at h
      cases c : q b.center with
      | none =>
        rw [c,hop] at h
        obtain rfl := Option.some.inj h
        exact ⟨j,by omega,hist⟩
      | some v =>
        rw [c,hop] at h
        exact ⟨j+1,by omega,.step hist c h⟩

variable [DecidableEq D] [Codec D]
def sectorBudget (m b : Nat) := footprint m (8*b+7) + footprint m (footprint m (8*b+7))+3

theorem run_width (vs : List D) (B : Rat) (pos : 0 < r) {k : Nat}
    (small : k ≤ attempts l.length B r) :
    width ((repeatN (stepE l r q) (some (Polytope.initial D l.length B)) k).map
      (shapeBits vs)) ≤ sectorBudget (width vs) (sweepSize l.length B r) := by
  cases e : repeatN (stepE l r q) (some (Polytope.initial D l.length B)) k with
  | none => change 1 ≤ _;unfold sectorBudget;omega
  | some a =>
    obtain ⟨j,p,h⟩ := run_reached l r q _ k e
    have z := stored_entries pos h (Nat.le_trans p small)
    let b := sweepSize l.length B r
    have c : width (Stored.save vs a.center) ≤ footprint (width vs) (8*b+7) :=
      saved_width (Nat.le_refl _) (fun i _ => Nat.le_trans (rwidth _).2
        (Nat.add_le_add (Nat.mul_le_mul_left _ (z.1 i)) (Nat.le_refl _)))
    have d : width (Stored.grid vs a.shape) ≤ footprint (width vs) (footprint (width vs) (8*b+7)) :=
      saved_width (Nat.le_refl _) (fun i _ => saved_width (Nat.le_refl _) (fun t _ =>
        Nat.le_trans (rwidth _).2 (Nat.add_le_add (Nat.mul_le_mul_left _ (z.2 i t)) (Nat.le_refl _))))
    change weight (Expr.node (encode (shapeBits vs a)) .tip) ≤ sectorBudget (width vs) b
    rw [weight_node,weight_tip]
    change width (shapeBits vs a)+1+1 ≤ _
    rw [shapeBits,width_pair,sectorBudget];omega

end OnlineRTSP.Bit
