import RP.SF165.Rate.Graph.Box

/-! Joint realization of the C17 real one-bit box on the original edge IDs.
Projection-zero edges have zero cost in this comparison, and repeated labels
have equal readouts on every sample. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq D] [DecidableEq E]
  {g : Net V E D} {P F A : Finset E} {s : E → Mask D}
  {R : Finset D} {r : E} {x : Mask D → ℚ}

def RealBox (F : Finset E) (s : E → Mask D) (R : Finset D) (r : E) (x : Mask D → ℚ) : Prop :=
  let v := clip R ∘ s
  x 0 = 0 ∧ x (v r) = 1 ∧
  (∀ e ∈ pool R F s,v e ≠ v r → 1/3 ≤ x (v e) ∧ x (v e) ≤ 2/3) ∧
  ∀ i ∈ pool R F s, ∀ j ∈ pool R F s,v i+v j=v r → x (v i)+x (v j) = 1

omit [Fintype V] [DecidableEq E] in
theorem represented (he : A.image (clip R ∘ s) = (pool R F s).image (clip R ∘ s))
    {e : E} (hi : e ∈ pool R F s) : ∃ i : ↥A, labels R s A i = clip R (s e) := by
  have hv : clip R (s e) ∈ A.image (clip R ∘ s) := by
    rw [he]; exact mem_image_of_mem (clip R ∘ s) hi
  obtain ⟨j,hj,eq⟩ := mem_image.mp hv
  exact ⟨⟨j,hj⟩,eq⟩

variable [Fintype D]

structure OnNames (g : Net V E D) (P F : Finset E) (s : E → Mask D)
    (R : Finset D) (r : E) (x : Mask D → ℚ) (μ : Law (Mask D)) : Prop where
  read : μ.Supports (fun z => pair (s r) z = 1 ∧ ∀ d ∉ R,z d = 0)
  paid : ∀ e ∈ F, μ.avg (oddVal (s e)) = x (clip R (s e))
  physical : ∀ z, g.realizes P (Net.support F s z) z
  same : μ.Supports (fun z => ∀ i j,clip R (s i) = clip R (s j) → pair (s i) z = pair (s j) z)

omit [Fintype V] [DecidableEq E] in
theorem on_names (hr : g.Routing P F s)
    (he : ∀ e ∈ pool R F s, ∃ i : ↥A, labels R s A i = clip R (s e))
    (hx : x 0=0) (p : Law (Mask D →ₗ[Bit] Bit))
    (hp : p.Supports (fun f => f (clip R (s r)) = 1))
    (hm : ∀ i : ↥A,p.avg (fun f => oneBit (f (labels R s A i))) = x (labels R s A i)) :
    OnNames g P F s R r x (p.map (names R)) := by
  constructor
  · intro i hi
    exact ⟨(names_eq R _ _).trans (hp i hi),fun _ hd => names_off _ _ hd⟩
  · intro e hE
    rw [Law.map_avg]
    simp only [oddVal,names_eq]
    by_cases h0 : clip R (s e) = 0
    · rw [h0,hx]
      simp only [map_zero,Law.const]
      rfl
    obtain ⟨i,hi⟩ := he e (in_pool.mpr ⟨hE,h0⟩)
    rw [← hi]
    exact hm i
  · exact g.support_join hr
  intro i _ j k h
  change pair (s j) (names R (p.out i)) = pair (s k) (names R (p.out i))
  rw [names_eq,names_eq,h]

theorem named_box (hm : g.Minimal P F) (hr : g.Routing P F s) (ht : r ∈ pool R F s)
    (hx : RealBox F s R r x) :
    ∃ μ, OnNames g P F s R r x μ := by
  obtain ⟨A,ha,he,X,hX,dec,H,c⟩ := physical_code hm hr R
  obtain ⟨h,hh⟩ := represented he ht
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hx
  have hbox : Box (labels R s A) h (x ∘ labels R s A) := by
    refine ⟨(congrArg x hh).trans h₁,?_,?_⟩
    · intro i hi
      exact h₂ _ (ha i.property) (fun eq => hi (c.unique (eq.trans hh.symm)))
    intro i j hij
    exact h₃ _ (ha i.property) _ (ha j.property) (hij.trans hh)
  obtain ⟨p,hp,hw⟩ := c.realbox hbox
  rw [hh] at hp
  exact ⟨_,on_names hr (A:=A) (R:=R) (fun _ hi => represented he hi) h₀ p hp hw⟩

end
end R65.Rate.Graph
