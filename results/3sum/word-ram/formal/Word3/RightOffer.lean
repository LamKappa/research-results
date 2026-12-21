import Word3.ProbeCuts

/-! Each right record has a unique interval, suffix and front for a
given left direct label. Distinct fronts can have equal shifts. -/
noncomputable section
set_option autoImplicit false
namespace Word3.Panel
open Orbit Probe Finset
open scoped Classical

variable {p d j : ℕ} [Fact p.Prime] {α F D Y T : Type}
  {hj : j ≤ ell p d} {τ : Origin d} {s : Binary (ell p d-j)}

def mark (e r : Direct p d) := e+(r+r)
def sent (e : Direct p d) (τ : Origin d) (hj : j ≤ ell p d) (s : Binary (ell p d-j))
    (r : Direct p d) := origin (mark e r) = τ ∧ back hj (nameOf (mark e r)) = s
def top (e : Direct p d) (hj : j ≤ ell p d) (r : Direct p d) :=
  front hj (nameOf (mark e r))

theorem locate (hp : 4 < p) (e r : Direct p d) (u : Binary j) :
    Valid p τ (splice hj s u) ∧ right e (dig p τ (splice hj s u)) = r ↔
      sent e τ hj s r ∧ u = top e hj r := by
  rw [right_iff hp]
  change Valid p τ _ ∧ dig p τ _ = mark e r ↔ _
  constructor
  · rintro ⟨hv,he⟩
    unfold sent top
    rw [←he,origin_dig hv,nameOf_dig hv,front_splice,back_splice]
    exact ⟨⟨rfl,rfl⟩,rfl⟩
  · rintro ⟨⟨h₁,h₂⟩,rfl⟩
    unfold top
    rw [←h₁,←h₂,splice_parts]
    exact ⟨valid_name _,dig_name _⟩

variable [DecidableEq T]

theorem at_one (φ : Binary j → T) (q : T) (z : ℤ) (P : Prop) (u₀ : Binary j)
    [Decidable P] (g : Binary j → ℤ)
    (h : ∀ u, g u = if φ u = q ∧ P ∧ u = u₀ then z else 0) :
    ∑ u, g u = if P ∧ φ u₀ = q then z else 0 := by
  rw [sum_eq_single u₀]
  · rw [h]
    simp [and_comm]
  · intro u _ hu
    rw [h,ite_eq_right (fun a => hu a.2.2)]
  · simp

variable [DecidableEq F] [DecidableEq D] [DecidableEq Y]

theorem collect (hp : 4 < p) (e : Direct p d) (τ : Origin d) (hj : j ≤ ell p d)
    (s : Binary (ell p d-j)) (φ : Binary j → T) (q : T)
    (a : Finset α) (x : α → Entry (Direct p d) F D Y) (w : α → ℤ)
    (f : F) (b : D) (y : Y) :
    (∑ u, if φ u = q then rightTable a x w e τ hj s u f b y else 0) =
    ∑ i ∈ a, if (sent e τ hj s (x i).1.1 ∧ (x i).1.2 = f ∧ (x i).2.1 = b ∧ (x i).2.2 = y)
        ∧ φ (top e hj (x i).1.1) = q then w i else 0 := by
  let g := fun u i => if φ u = q then
    (if Valid p τ (splice hj s u) then
      (if x i = ((right e (dig p τ (splice hj s u)),f),(b,y)) then w i else 0)
      else 0) else 0
  have step (u : Binary j) :
      (if φ u = q then rightTable a x w e τ hj s u f b y else 0) = ∑ i ∈ a, g u i := by
    by_cases hu : φ u = q
    · by_cases hv : Valid p τ (splice hj s u) <;> simp [rightTable,hu,hv,mass,g]
      apply sum_congr rfl
      intro z _
      split <;> simp
    · simp [hu,g]
  simp_rw [step]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply at_one φ q (w i)
  intro u
  have hz := locate (τ:=τ) (hj:=hj) (s:=s) hp e (x i).1.1 u
  dsimp only [g]
  generalize x i = z at *
  rcases z with ⟨⟨v,v'⟩,l,r⟩
  simp only [Prod.mk.injEq,←ite_and,eq_comm (a:=v)]
  dsimp only at hz
  apply if_congr _ rfl rfl
  tauto

end Word3.Panel
