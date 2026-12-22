import RP.SF167.Leaders
import RP.SF167.Lifetime
import RP.SF167.Replay
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {P Q H K : Finset E} {h : History E}


/-- Eligible names are read from the true old history. Leaders for a later
interval are retained during every earlier interval, even across zero ticks. -/
inductive Roster : Finset E → History E → Finset V → (V → ℚ) → Prop
  | done {P : Finset E} (done : g.serves P) : Roster P .done ∅ (fun _ => 0)
  | tick {P : Finset E} {i : E} {t : ℚ} {h : History E} {S B : Finset V} {p : V → ℚ} (nn : 0 ≤ t) (now : g.Leaders P S)
      (sub : B ⊆ S) (tail : Roster (insert i P) h B p) :
      Roster P (.tick i t h) S (payNow t S p)

omit [Fintype V] in
theorem first_leaders (hr : g.Roster P h S p) : g.Leaders P S := by
  cases hr with
  | done hs =>
    refine ⟨by simp,by simp [independent],?_⟩
    intro v hv
    obtain ⟨y,h⟩ := hv
    exact False.elim (h.1 (g.open_unfinished h hs))
  | tick _ hh _ _ => exact hh

theorem roster_exists (ha : g.Progress P w h) : ∃ S p, g.Roster P h S p := by
  induction ha with
  | done h => exact ⟨_,_,.done h⟩
  | @tick P w i t h _ _ ht _ _ _ ih =>
    obtain ⟨B,p,hb⟩ := ih
    have hh := g.first_leaders hb
    have hv : ∀ v ∈ B, g.pending P v := fun _ h => g.pending_down (subset_insert i P) (hh.valid _ h)
    have hs : g.independent P B := fun _ h1 _ h2 hw =>
      hh.sep _ h1 _ h2 (g.lift_walk hw (subset_insert i P))
    obtain ⟨S,hS,hsub⟩ := g.leaders_extend hv hs
    exact ⟨_,_,.tick ht hS hsub hb⟩

theorem prize_balance (hr : g.Roster P h S p) :
    (∀ x, 0 ≤ p x) ∧ (∀ x ∉ S, p x = 0) ∧ (∑ v, p v) = 2*g.volume h P := by
  induction hr with
  | done => simp [volume]
  | @tick P i t h S B p ht hL hsub _ ih =>
    refine ⟨?_,?_,?_⟩
    · intro x
      unfold payNow
      split <;> linarith only [ht,ih.1 x]
    · intro x hx
      simp [payNow,hx,ih.2.1 x (fun h => hx (hsub h))]
    · simp only [payNow,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
        univ_inter,sum_const,nsmul_eq_mul,ih.2.2,g.leaders_card hL,volume]
      ring

def finalIds : History E → Finset E → Finset E
  | .done,P => P
  | .tick i _ h,P => finalIds h (insert i P)

omit [Fintype V] [DecidableEq V] in
theorem final_sub (h : History E) (P : Finset E) : P ⊆ finalIds h P := by
  induction h generalizing P with
  | done => exact Subset.refl _
  | tick i _ h ih => exact (subset_insert i P).trans (ih _)

omit [DecidableEq V] [Fintype V] in
theorem no_delay (h : History E) (hw : g.walk P x y) :
    g.untilJoined h P x y = 0 := by
  induction h generalizing P with
  | done => rfl
  | tick i _ h ih =>
    rw [untilJoined,ite_eq_left hw,zero_add,ih (g.lift_walk hw (subset_insert i P))]

omit [Fintype V] in
theorem wait_nonneg (hr : g.Roster P h S p) (x y : V) : 0 ≤ g.untilJoined h P x y := by
  induction hr with
  | done => exact le_rfl
  | tick ht _ _ _ ih =>
    rw [untilJoined]
    exact add_nonneg (by split <;> first | exact ht | exact le_rfl) ih

end
end R67.Net
