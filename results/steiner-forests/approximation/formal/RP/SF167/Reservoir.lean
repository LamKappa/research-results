import RP.SF167.Fuel
namespace R67.Closure
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X] [DecidableEq X] {a : X → X → Prop} {w : X → ℚ}
variable {s : State X} {u v x y : X} {t n : ℕ}


def Closed (a : X → X → Prop) (S : Finset X) :=
  ∀ x ∈ S,∀ y,a x y → y∈S

def startSet (s : State X) := univ.filter (fun x => 0<s.2.2 x)
def expand (a : X → X → Prop) (S : Finset X) :=
  univ.filter fun y => y ∈ S ∨ ∃ x ∈ S,a x y

variable {S U : Finset X}
theorem mem_exp : y ∈ expand a S ↔ y ∈ S ∨ ∃ x ∈ S,a x y := by simp [expand]
theorem grows (a : X → X → Prop) (S : Finset X) : S ⊆ expand a S :=
  fun _ h => mem_exp.mpr (Or.inl h)
theorem stays (hc : Closed a U) (hs : S ⊆ U) : expand a S ⊆ U := by
  intro y hy
  rcases mem_exp.mp hy with hh|⟨x,hx,he⟩
  · exact hs hh
  exact hc x (hs hx) y he
theorem closed_iter (hc : Closed a U) (hs : S ⊆ U) (n : ℕ) :
    (expand a)^[n] S ⊆ U := by
  induction n with
  | zero => exact hs
  | succ n ih => rw [Function.iterate_succ_apply'];exact stays hc ih

theorem start_inside (a : X → X → Prop) (S : Finset X) (n : ℕ) : S ⊆ (expand a)^[n] S := by
  induction n with
  | zero => exact Subset.refl _
  | succ n ih => rw [Function.iterate_succ_apply'];exact ih.trans (grows ..)

theorem no_growth (hc : Closed a S) : expand a S=S :=
  Subset.antisymm (stays hc (Subset.refl _)) (grows ..)

theorem increasing (hc : ¬Closed a S) : S.card<(expand a S).card := by
  refine card_lt_card ⟨grows ..,fun he => hc ?_⟩
  intro x hx y hy
  exact he (mem_exp.mpr (Or.inr ⟨x,hx,hy⟩))
theorem visible (a : X → X → Prop) (S : Finset X) (n : ℕ) :
    Closed a ((expand a)^[n] S) ∨ n≤((expand a)^[n] S).card := by
  induction n with
  | zero => exact Or.inr (Nat.zero_le _)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    by_cases hc : Closed a ((expand a)^[n] S)
    · rw [no_growth hc];exact Or.inl hc
    exact Or.inr ((ih.resolve_left hc).trans_lt (increasing hc))
theorem saturated (a : X → X → Prop) (S : Finset X) :
    Closed a ((expand a)^[Fintype.card X] S) := by
  rcases visible a S (Fintype.card X) with hh|hh
  · exact hh
  have he := eq_of_subset_of_card_le (subset_univ ((expand a)^[Fintype.card X] S))
    (by rw [card_univ];exact hh)
  rw [he]
  exact fun _ _ _ _ => mem_univ _

def side (a : X → X → Prop) (s : State X) :=
  (expand (stepTo a s))^[Fintype.card X] (startSet s)

theorem side_closed (a : X → X → Prop) (s : State X) : Closed a (side a s) :=
  fun x hx y hy => saturated (stepTo a s) (startSet s) x hx y (Or.inl hy)

omit [DecidableEq X] in
theorem positive_start : x ∈ startSet s ↔ 0<s.2.2 x := by simp [startSet]
theorem elevation (h : Legal a w s) (ht : ∀ x,¬can s x) (n : ℕ) :
    ∀ x ∈ (expand (stepTo a s))^[n] (startSet s),top X ≤ s.1 x+n := by
  induction n with
  | zero =>
    intro x hx
    exact le_of_not_gt fun hh => ht x ⟨positive_start.mp hx,hh⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro x hx
    rcases mem_exp.mp hx with he|⟨u,hu,ha⟩
    · exact (ih x he).trans (Nat.le_succ _)
    have hh := ih u hu
    have h' := h.height u x ha
    omega

theorem inside_positive (h : Legal a w s) (ht : ∀ x,¬can s x) (hx : x∈side a s) :
    0≤s.2.2 x := by
  by_contra! hn
  have he := elevation h ht _ _ hx
  rw [h.sink x hn,zero_add,top] at he
  exact (Nat.lt_irrefl _ he).elim

end
end R67.Closure
