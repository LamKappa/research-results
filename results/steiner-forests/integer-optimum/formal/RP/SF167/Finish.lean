import RP.SF167.Residual

/-! Reading back a physical answer, breaking ties by position, deleting
redundant IDs and evaluating the real bill, including all free edges. -/
namespace R67.Net
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [DecidableEq E] (g : Net V E D)

def prune : List E → Finset E → Finset E
  | [], S => S
  | e::es, S => prune es (if g.serves (S.erase e) then S.erase e else S)

theorem prune_spec (es : List E) (S : Finset E) (hf : g.serves S) :
    g.prune es S ⊆ S ∧ g.serves (g.prune es S) ∧
    ∀ e ∈ es, e ∈ g.prune es S → ¬ g.serves ((g.prune es S).erase e) := by
  induction es generalizing S with
  | nil => exact ⟨Subset.refl S,hf,by simp⟩
  | cons e es ih =>
    simp only [prune]
    split
    next h =>
      obtain ⟨sub,serv,rest⟩ := ih _ h
      refine ⟨sub.trans (erase_subset _ _),serv,?_⟩
      intro x hx hmem
      rcases List.mem_cons.mp hx with rfl|hin
      · exact False.elim ((mem_erase.mp (sub hmem)).1 rfl)
      · exact rest x hin hmem
    next h =>
      obtain ⟨sub,serv,rest⟩ := ih _ hf
      refine ⟨sub,serv,?_⟩
      intro x hx hmem
      rcases List.mem_cons.mp hx with rfl|hin
      · intro hdel
        apply h
        apply g.lift_serves hdel
        intro i hi
        obtain ⟨h1,h2⟩ := mem_erase.mp hi
        exact mem_erase.mpr ⟨h1,sub h2⟩
      · exact rest x hin hmem

theorem prune_all (es : List E) (S : Finset E) (hf : g.serves S)
    (hc : ∀ e ∈ S, e ∈ es) :
    g.serves (g.prune es S) ∧ g.forest (g.prune es S) ∧ g.bill (g.prune es S) ≤ g.bill S := by
  obtain ⟨sub,h1,h2⟩ := g.prune_spec es S hf
  exact ⟨h1,g.minimal_forest h1 (fun e he => h2 e (hc e (sub he)) he),g.bill_mono sub⟩

/-- Break ties in favor of the stopping solution and then later entries. -/
def cheapestOf (stop : Finset E) : List (Finset E) → Finset E
  | [] => stop
  | a::as =>
    let b := cheapestOf stop as
    if g.bill a < g.bill b then a else b

omit [DecidableEq E] in
theorem cheapestOf_spec (stop : Finset E) (as : List (Finset E)) :
    g.cheapestOf stop as ∈ stop :: as ∧
    ∀ x ∈ stop :: as, g.bill (g.cheapestOf stop as) ≤ g.bill x := by
  induction as with
  | nil => simp [cheapestOf]
  | cons a as ih =>
    obtain ⟨h1,h2⟩ := ih
    simp only [cheapestOf]
    split
    next h =>
      refine ⟨by simp,?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with h'|h'|h'
      · exact h.le.trans (h2 _ (List.mem_cons.mpr (.inl h')))
      · exact h'.symm ▸ le_rfl
      · exact h.le.trans (h2 _ (List.mem_cons.mpr (.inr h')))
    next h =>
      refine ⟨by simp only [List.mem_cons] at h1 ⊢; tauto,?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with h'|h'|h'
      · exact h2 _ (List.mem_cons.mpr (.inl h'))
      · rw [h']; exact le_of_not_gt h
      · exact h2 _ (List.mem_cons.mpr (.inr h'))

variable [Fintype E]
def returned (out : Option (Finset E)) (ρ : ℚ) : Prop :=
  match out with
  | none => ¬∃ H, g.serves H
  | some H => g.serves H ∧ g.forest H ∧ g.bill H ≤ ρ*g.opt ∅ ∧ (g.opt ∅ = 0 → g.bill H = 0)

def finish (es : List E) (core : Finset E) : Option (Finset E) :=
  if g.possible then some (g.prune es (g.free ∪ core)) else none

theorem finish_spec {ρ : ℚ} (es : List E) (all : ∀ e, e ∈ es) (core : Finset E)
    (h : g.possible → g.completes g.free core ∧ g.bill core ≤ ρ*g.opt g.free) :
    g.returned (g.finish es core) ρ := by
  unfold finish
  split
  next h1 =>
    obtain ⟨hf,hb⟩ := h h1
    obtain ⟨hs,ht,hc⟩ := g.prune_all es _ hf (fun i _ => all i)
    rw [g.free_opt h1] at hb
    have h2 : g.bill (g.prune es (g.free ∪ core)) ≤ ρ * g.opt ∅ := by
      exact hc.trans ((g.union_le _ _).trans (by rw [g.free_zero,zero_add]; exact hb))
    refine ⟨hs,ht,h2,?_⟩
    intro he
    rw [he,mul_zero] at h2
    exact le_antisymm h2 (g.bill_nn _)
  next h1 =>
    exact mt g.possible_iff.mpr h1

end
end R67.Net
