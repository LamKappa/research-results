import RP.SF167.LiftPay
/-! A public request involves at most rank many pairs. In the lift one
copy of each edge of a consistent part suffices. Every projected solution
is charged by the physical union. -/
namespace R67.Lift
open Finset
open scoped Classical
noncomputable section
variable {V E D I : Type} [DecidableEq E] [Fintype I] [DecidableEq D]
    [QCode D] [QCode E] [QCode I] [QCode V]
    [Fintype V] [DecidableEq V] [Fintype E] [Fintype D]
    (g : Net V E D) (P : Finset E) (σ : I → Mask D)
def expense (T : Finset (Chord E I)) (J : Finset (Arc E D I)) :=
    (lift g P σ).bill J + g.bill ((T.image Prod.fst) \ P)

def admissible (T : Finset (Chord E I)) :=
    T.card ≤ Fintype.card I ∧ generates σ (T.image test)

variable {g P σ}
theorem quote (h : ∀ i, ∃ f, g.closed P f ∧ g.sig f=σ i) {Q : Finset E}
    (hQ : detects g P Q (rows σ univ)) :
    ∃ T, admissible σ T ∧ ∃ J, (lift g P σ).onNames T J ∧ expense g P σ T J ≤ g.bill Q := by
  obtain ⟨A,hA,⟨φ,hφ⟩,hb⟩ := maximal Q (constant h)
  obtain ⟨B,hB,hk,hg⟩ := select hA hφ hQ
  let T := B.image (task g φ)
  have hp : T.image test = B.image (gap g φ) := by rw [show T=B.image (task g φ) from rfl,image_image];rfl
  have ht : T.image Prod.fst = B := by
    unfold T
    rw [image_image]
    exact image_id
  have hu : ∀ e ∈ B,boundary g P A e := fun e he => hb _ (mem_sdiff.mp (hB he)).1
  refine ⟨T,⟨card_image_le.trans hk,by rw [hp];exact hg⟩,_,lift_tasks hφ hu,?_⟩
  rw [expense,ht]
  have ha := lift_bill g P A σ φ
  have hq := g.bill_mono (show B \ P ⊆ Q \ A from sdiff_subset.trans hB)
  linarith only [ha,hq,g.bill_diff hA]

/-- This optimization is over constant many lift requests. -/
def optimum (g : Net V E D) (P : Finset E) (σ : I → Mask D) (Q : Finset E) :=
  Disjoint P Q ∧ detects g P Q (rows σ univ) ∧
     ∀ U, detects g P U (rows σ univ) → g.bill Q ≤ g.bill U

theorem cheapest (h : ∀ i, ∃ f, g.closed P f ∧ g.sig f=σ i)
    {T : Finset (Chord E I)} {J : Finset (Arc E D I)}
    (ht : admissible σ T) (hj : (lift g P σ).onNames T J)
    (best : ∀ T', admissible σ T' → ∀ J', (lift g P σ).onNames T' J' →
      expense g P σ T J ≤ expense g P σ T' J') :
    optimum g P σ (supply P T J) := by
  refine ⟨unpaid _ _ _,restored ht.2 hj,?_⟩
  intro Q hQ
  obtain ⟨U,hu,Z,hZ,he⟩ := quote h hQ
  exact (supply_cost (σ:=σ) _ _).trans ((best _ hu _ hZ).trans he)

theorem rejected (h : ∀ i, ∃ f, g.closed P f ∧ g.sig f=σ i) {c : ℚ}
    (none : ∀ T, admissible σ T → ∀ J, (lift g P σ).onNames T J →
      c ≤ expense g P σ T J) :
    ∀ Q, detects g P Q (rows σ univ) → c ≤ g.bill Q := by
  intro Q hQ
  obtain ⟨T,ht,J,hj,he⟩ := quote h hQ
  exact (none _ ht _ hj).trans he

end
end R67.Lift
