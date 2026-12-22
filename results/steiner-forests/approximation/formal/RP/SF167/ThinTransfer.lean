import RP.SF167.SizedGroups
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
def room (cfg : Setup) := quotaFor cfg.n ≤ cfg.b

omit [DecidableEq D] [Fintype E] in
theorem budget_for (a : Scene g P F h Y T) {e : Finset V → ℚ}
    (h₁ : ∀ J,0≤e J) {n : ℕ} (hn : threshold rounds ≤ n)
    (h₂ : (n:ℚ)*(∑ J,e J) ≤ 6*ε*∑ J,age g P F T J) :
    ∑ i ∈ univ.biUnion (a.exceptions e),g.publicTime P h i ≤ 6*ε*g.bill F := by
  have hv := total_ages a.clock a.minimal a.history
  refine (a.entire_exception h₁).trans ?_
  calc
    _ ≤ 2*(n:ℚ)*(∑ J,e J) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num)) (sum_nonneg fun _ _ => h₁ _)
    _ ≤ _ := by linarith only [h₂,mul_le_mul_of_nonneg_left hv eps_pos.le]

omit [DecidableEq D] [Fintype E] in
theorem for_thin (a : Scene g P F h Y T) {R : Finset V → Finset V → Prop}
    (hr : Thin univ R) (hn : threshold rounds ≤ cfg.n) (hh : room cfg) :
    ∃ Q Z,a.Matches cfg R Q Z := by
  obtain ⟨f,hf,e,he,hcut,hlim⟩ := rescale hr a.floor.1 (age_nn g P F T) a.reached_floor cfg.n
  refine ⟨classes f,univ.biUnion (a.exceptions e),grow_groups (by_class hf) hh,
    biUnion_subset.mpr (fun _ _ => filter_subset ..),a.budget_for he hn hlim,?_⟩
  intro i hi hk hm J J' hj hR
  have h₁ : J ∈ owners g P F i := by rw [hj];exact mem_insert_self ..
  have h₂ : J' ∈ owners g P F i := by rw [hj];exact mem_insert_of_mem (mem_singleton_self _)
  apply class_pair hj
  by_contra he
  rcases hcut J J' hR he with h|h
  · exact hm (a.excluded hi hk h₁ h₂ h)
  rw [min_comm] at h
  exact hm (a.excluded hi hk h₂ h₁ h)

omit [DecidableEq D] [Fintype E] in
theorem base_fits (a : Scene g P F h Y T) (hn : threshold rounds ≤ cfg.n) (hh : room cfg) :
    Grouped V cfg.b a.baseGroups := grow_groups a.group_base ((initial_fits hn).trans hh)

omit [DecidableEq D] [Fintype E] in
theorem every_pair {R : Finset V → Finset V → Prop} {Z : Finset (Mask D)} {G : Partition V}
    (hm : a.Matches cfg R G Z)
    (hi : i ∈ g.labels P h) (hk : a.known i) (hz : i ∉ Z)
    (hown : owners g P F i={J,J'}) (he : R J J' ∨ R J' J) :
    together g P F G i := by
  rcases he with h|h
  · exact hm.pair hi hk hz hown h
  exact hm.pair hi hk hz (hown.trans (pair_comm ..)) h
end Scene
end Season
end Era
end
end R67
