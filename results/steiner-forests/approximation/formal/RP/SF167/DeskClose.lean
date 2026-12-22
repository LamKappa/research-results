import RP.SF167.DeskStart
namespace R67.Net.Band
noncomputable section
open Finset
open scoped Classical
open Collection ForestDP
variable {V E D : Type} [QCode V] [QCode E] [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk
variable {h f e : Claim V E}

variable {t₀ : Table g N p L} {m₀ u₀ : V → V → ℚ} {f₀ : V → V → Claim V E}
  {w₀ : List (V × V)} {τ : List V}

variable {j₀ : Note V ℚ}

def weave (g : Net V E D) (p : V → ℚ) (f : Sheet V E) :
    Finset V → Claim V E → List (V × V) → Claim V E
  | _,h,[] => h
  | X,h,(x,y)::l => weave g p f (insert y X) (attach g p X h x y (f x y)) l

theorem flight_weave (hp : ∀ v, 0 ≤ p v) (hb : peak p L ≤ b) (hf : Backed t₀ f₀)
    (h₁ : Flight g N (t₀.arc b) x y j₀) (hh : Valid g N p L v X a h) (hx : x ∈ X) :
    Valid g N p L v (insert y X) (a+j₀.fee) (weave g p f₀ X h j₀.trace) := by
  induction h₁ generalizing X h a with
  | stay x =>
    rw [insert_eq_of_mem hx]
    simpa only [add_zero,weave] using hh
  | @go x y z j hw _ ih =>
    have h1 := append_arc hp hb hh hx (hf _ _ hw)
    have h2 := ih h1 (mem_insert_self _ _)
    exact h2.weaken (insert_subset_insert _ (subset_insert _ _)) (Subset.refl _)
      (add_assoc _ _ _).le

def recover (g : Net V E D) (p : V → ℚ)
    (m : V → V → ℚ) (f : Sheet V E) (routes : V → V → Note V ℚ) : Sheet V E :=
  square univ.serial (nil V E) fun x y =>
    let j := routes x y
    if m x y ≤ j.fee then f x y else weave g p f {x} (nil V E) j.trace

def closed (g : Net V E D) (N : Finset E) (p : V → ℚ) (L : Finset V)
    (m : V → V → ℚ) (f : Sheet V E) : Sheet V E :=
  recover g p m f (routeGrid g N (fun x y => m x y + margin (peak p L)))

theorem supports_closed (hp : ∀ v, 0 ≤ p v) (hf : Backed t₀ f₀) :
    Supports g N p L t₀.closedCost (closed g N p L t₀.toll f₀) := by
  intro x y hw
  obtain ⟨h1,_,h2⟩ := grid_spec (fun _ _ h => t₀.nonneg le_rfl h) hw
  unfold closed recover
  rw [square_eq (by simp)]
  change Valid _ _ _ _ _ _ (min (t₀.toll x y) (routeCost g N (t₀.arc (peak p L)) x y))
    (if t₀.toll x y ≤ (routeGrid g N (t₀.arc (peak p L)) x y).fee then f₀ x y else _)
  split
  next h =>
    rw [min_eq_left (h.trans_eq h2)]
    exact (hf _ _ hw).toValid
  next h =>
    rw [min_eq_right (h2.symm.trans_le (le_of_not_ge h))]
    have he := flight_weave hp le_rfl hf h1 (nil_ok _ _ _ _ x) (mem_singleton_self _)
    rw [zero_add,h2,pair_comm] at he
    exact he
end Desk
end
end R67.Net.Band
