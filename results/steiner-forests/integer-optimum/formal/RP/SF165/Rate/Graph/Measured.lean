import RP.SF165.Rate.Graph.Buy

/-! Access to the exact one-bit core used by the public price bound. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {V E D : Type} [DecidableEq D] [Fintype D] [DecidableEq E]
  {F P : Finset E} {s : E → Mask D} {R : Finset D} {r : E}
  {g : Net V E D} {z : Mask D} {x : Mask D → ℚ} {μ : Law (Mask D)}

def unitRead (z : Mask D) : Mask D →ₗ[Bit] Mask (Fin 1) :=
  Supply.Pins.Measurement.family (fun _ => z)

omit [DecidableEq D] [DecidableEq E] in
theorem unitRead_zero {y : Mask D} : unitRead z y=0 ↔ pair y z=0 := by
  constructor
  · exact fun h => congrFun h 0
  exact fun h => funext fun _ => h

omit [DecidableEq D] [DecidableEq E] in
theorem unitRead_support (F : Finset E) (s : E → Mask D) (z : Mask D) :
    Net.support F s z=Supply.Pins.Measurement.core F s (unitRead z) := by
  ext e
  simp only [Net.support,Supply.Pins.Measurement.core,mem_filter,ne_eq,unitRead_zero]

omit [DecidableEq E] [DecidableEq D] in
theorem unitRead_faithful {y : Mask D} (hy : pair y z=1) :
    faithful (unitRead z) (rows id {y}) := by
  intro x hx he
  obtain ⟨A,ha,eq⟩ := small_support hx
  rcases A.eq_empty_or_nonempty with h|⟨i,hi⟩
  · rw [h,sum_empty] at eq
    exact eq.symm
  have h₁ := mem_singleton.mp (ha hi)
  subst i
  have h₂ := Subset.antisymm ha (singleton_subset_iff.mpr hi)
  rw [h₂,sum_singleton,id_eq] at eq
  rw [←eq,unitRead_zero,hy] at he
  exact (one_ne_zero he).elim

omit [DecidableEq E] in
theorem OnNames.measurement (a : OnNames g P F s R r x μ) :
    μ.Supports (fun z => Supply.Pins.Measurement.uses R (unitRead z) ∧
      faithful (unitRead z) (rows id {s r}) ∧
      Net.support F s z=Supply.Pins.Measurement.core F s (unitRead z)) := by
  intro j hj
  obtain ⟨h₁,h₂⟩ := a.read j hj
  exact ⟨Supply.Pins.Measurement.masks (fun _ => h₂),unitRead_faithful h₁,unitRead_support ..⟩

def unspent (S : Finset E) (e : E) : ℚ := if e ∈ S then 0 else 1

theorem unspent_range (S : Finset E) (e : E) : 0 ≤ unspent S e ∧ unspent S e ≤ 1 := by
  unfold unspent
  split <;> simp

omit [DecidableEq D] in
theorem unitRead_unused {e : E} (he : e ∈ F) (s : E → Mask D) (z : Mask D) :
    unspent (Net.support F s z) e=1-oddVal (s e) z := by
  by_cases h : pair (s e) z=0 <;> simp [unspent,Net.support,oddVal,oneBit,h,he]

theorem OnNames.unused (a : OnNames g P F s R r x μ) (e : E) (he : e ∈ F) :
    μ.avg (fun z => unspent (Net.support F s z) e) = 1-x (clip R (s e)) := by
  rw [μ.congr (f:=fun z => unspent (Net.support F s z) e) (g:=fun z => 1-oddVal (s e) z)
    (fun _ _ => unitRead_unused he s _),μ.sub,μ.const,a.paid e he]

end
end R65.Rate.Graph
