import RP.SF167.GroupsFor
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}


open Clusters
def exceptions (a : Scene g P F h Y T) (e : Finset V → ℚ) (J : Finset V) :=
  (g.labels P h).filter fun i => a.known i ∧ J ∈ owners g P F i ∧
    ∀ r ∈ T,∀ U ∈ g.active r.old,word g U=i → r.finish ≤ e J

omit [DecidableEq D] [Fintype E] in
theorem exceptions_bound (a : Scene g P F h Y T) {e : Finset V → ℚ}
    (he : ∀ J,0 ≤ e J) (J : Finset V) :
    ∑ i ∈ a.exceptions e J,g.publicTime P h i ≤ 2*(threshold rounds:ℚ)*e J := by
  refine le_trans (funded_prefix a.clock (he J) (R:=a.pivot J) (filter_subset _ _) ?_ ?_) ?_
  · intro i hi
    exact a.pivots (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2.1
  · intro r hr U hu hU
    exact (mem_filter.mp hU).2.2.2 _ hr _ hu rfl
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (a.pivot_high J)) (by norm_num)) (he J)

omit [DecidableEq D] [Fintype E] in
theorem entire_exception (a : Scene g P F h Y T) {e : Finset V → ℚ}
    (he : ∀ J,0 ≤ e J) :
    ∑ i ∈ univ.biUnion (a.exceptions e),g.publicTime P h i ≤ 2*(threshold rounds:ℚ)*∑ J,e J := by
  have hx := bi_cost (g.publicTime P h) (g.public_nn P h) (a.exceptions e) univ
  rw [mul_sum]
  exact hx.trans (sum_le_sum fun J _ => a.exceptions_bound he J)

omit [DecidableEq D] [Fintype E] in
theorem excluded (a : Scene g P F h Y T) {e : Finset V → ℚ}
    (hi : i ∈ g.labels P h) (hk : a.known i) (hJ : J ∈ owners g P F i)
    (hJ' : J' ∈ owners g P F i) (hh : min (age g P F T J) (age g P F T J') ≤ e J) :
    i ∈ univ.biUnion (a.exceptions e) := by
  refine mem_biUnion.mpr ⟨J,mem_univ _,mem_filter.mpr ⟨hi,hk,hJ,?_⟩⟩
  intro r hr U hu he
  subst i
  exact (le_min (owner_age a.clock hr (active_at hJ hu)) (owner_age a.clock hr
    (active_at hJ' hu))).trans hh

omit [DecidableEq D] [Fintype E] in
theorem reached_floor (a : Scene g P F h Y T) (J : Finset V)
    (hn : 0 < age g P F T J) : a.scale ≤ age g P F T J := by
  rcases (T.filter fun r => 0 < count g P F r J).eq_empty_or_nonempty with he|⟨r,hr⟩
  · simp [age,he] at hn
  obtain ⟨hr,h₁⟩ := mem_filter.mp hr
  exact (a.floor.2 r hr).trans (owner_age a.clock hr h₁)

structure Matches (a : Scene g P F h Y T) (cfg : Setup) (R : Finset V → Finset V → Prop)
    (Q : Partition V) (Z : Finset (Mask D)) : Prop where
  group : Grouped V cfg.b Q
  admissible : Z ⊆ g.labels P h
  loss : ∑ i ∈ Z,g.publicTime P h i ≤ 6*ε*g.bill F
  pair : ∀ ⦃i⦄,i ∈ g.labels P h → a.known i → i ∉ Z → ∀ ⦃J J'⦄,
      owners g P F i={J,J'} → R J J' → together g P F Q i
end Scene
end Season
end Era
end
end R67
