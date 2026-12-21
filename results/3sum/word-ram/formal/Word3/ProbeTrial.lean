import Word3.ProbeEvents
import Word3.RankPlan
import Word3.RankTail

/-!
The unfiltered event set is a proof object for the Rank.Returns contract.
The actual trial count is read from directories. Extending a tail by a row
cuts down exactly this same set by its original residual, including every
invalid extension.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 1024
namespace Word3.Probe
open Orbit Finset
open scoped Classical

variable {α F D U K : Type} {p m d v : ℕ} [Fact p.Prime]
   [AddCommGroup F] [AddCommGroup D] [DecidableEq F] [DecidableEq D]

abbrev Prefix (p m d : ℕ) (F D : Type) [AddCommGroup F] [AddCommGroup D] :=
  Rank.Dig p m →+ (Direct p d × F × D)

def labelOf (π : Prefix p m d F D) (y : Rank.Dig p m →ₗ[ZMod p] Rank.Dig p v)
    (x : Rank.Dig p m) : Entry (Direct p d) F D (Rank.Dig p v) :=
  (((π x).1,(π x).2.1),((π x).2.2,y x))

def projected (X : Rank.Data α p m) (π : Prefix p m d F D)
    (y : Rank.Dig p m →ₗ[ZMod p] Rank.Dig p v) :
    Lanes α (Direct p d) F D (Rank.Dig p v) :=
  ⟨X.left,X.right,X.target,labelOf π y ∘ X.x,labelOf π y ∘ X.y,labelOf π y ∘ X.z⟩

def diff (X : Rank.Data α p m) (a b c : α) := X.x a + X.y b - X.z c

section
variable {Y : Type} [AddCommGroup Y] [DecidableEq Y] [DecidableEq K] [Fintype U]

theorem keys_iff (L : Lanes α (Direct p d) F D Y) (A : Adapter F D U K)
    (τ : Origin d) (g : Name p d) (h : Returned α U g) :
    h ∈ returns L A τ g ↔ h.1 ∈ hits L A τ g ∧ h.2.1 ∈ L.left ∧
      high (L.x h.2.1) = high (known L A τ g h.1 + translation A g h.2.2) ∧
      (L.x h.2.1).2.2 + (L.y h.1.2).2.2 = (L.z h.1.1.1).2.2 := by
  rw [return_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  have ht : (known L A τ g h.1 + translation A g h.2.2).2.2 =
      (L.z h.1.1.1).2.2 - (L.y h.1.2).2.2 := add_zero _
  constructor
  · intro he
    exact ⟨congrArg high he,eq_sub_iff_add_eq.mp ((congrArg (fun a => a.2.2) he).trans ht)⟩
  · rintro ⟨he,hy⟩
    have h1 := congrArg Prod.fst he
    have h2 := congrArg (fun a => a.2.1) he
    have h3 := congrArg (fun a => a.2.2) he
    exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 ((eq_sub_iff_add_eq.mpr hy).trans ht.symm))

end

variable (X : Rank.Data α p m) (π : Prefix p m d F D)
    (y : Rank.Dig p m →ₗ[ZMod p] Rank.Dig p v) (r : Rank.Row p m)

theorem tail_test (a b c : α) :
    Rank.Plan.prepend y r (X.x a) + Rank.Plan.prepend y r (X.y b) =
        Rank.Plan.prepend y r (X.z c) ↔
      y (X.x a) + y (X.y b) = y (X.z c) ∧ r (diff X a b c) = 0 := by
  rw [←map_add,Rank.Plan.prepend_eq,diff,map_sub,sub_eq_zero,map_add]

theorem exact_trial [Fintype U] [DecidableEq K] (A : Adapter F D U K)
    (τ : Origin d) (g : Name p d) (h : Returned α U g) :
    h ∈ returns (projected X π (Rank.Plan.prepend y r)) A τ g ↔
      h ∈ returns (projected X π y) A τ g ∧ r (diff X h.2.1 h.1.2 h.1.1.1) = 0 := by
  rw [keys_iff,keys_iff]
  have ht := tail_test X y r h.2.1 h.1.2 h.1.1.1
  change _ ∧ _ ∧ _ ∧
    Rank.Plan.prepend y r (X.x h.2.1) + Rank.Plan.prepend y r (X.y h.1.2) =
      Rank.Plan.prepend y r (X.z h.1.1.1) ↔ _
  rw [ht]
  simp only [and_assoc]
  rfl

omit [DecidableEq F] [DecidableEq D] in
theorem original_ne (a b c : α)
    (hne : (π (X.x a)).1 + (π (X.y b)).1 ≠ (π (X.z c)).1) : diff X a b c ≠ 0 := by
  intro he
  unfold diff at he
  exact hne (congrArg Prod.fst (show π (X.x a) + π (X.y b) = π (X.z c) by
    rw [← map_add,sub_eq_zero.mp he]))

end Word3.Probe
