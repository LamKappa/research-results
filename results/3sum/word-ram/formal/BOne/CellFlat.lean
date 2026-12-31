import BOne.CellWidth
import OAI.LinearAlgebra.SpectralBooks.FlatLaw

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Check every input to the pinned Euclidean price theorem.
The map only needs to preserve distances on the specified convex set. -/
open OAI.LinearAlgebra.SpectralBooks
variable {X K E : Type} [MetricSpace X] [Field K] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {T : ConeData X}
variable {A : Prices.Atlas K X} {C : Set E} (φ : E → X)
  (iso : ∀ x ∈ C, ∀ y ∈ C, dist (φ x) (φ y) = dist x y)
  (hc : Convex ℝ C)
include iso hc
theorem synchronized (A : Prices.Atlas K X) :
    JointlyConvexPriceOn C (fun S => Diagonal.cost A (S.image φ)) := by
  intro P hp hC a b ha hb h
  simp only [image_image]
  have e : 1-b=a := by linarith
  have ht := convex_cost A (S:=P.image (φ ∘ Prod.fst)) (U:=P.image (φ ∘ Prod.snd))
    (V:=P.image (φ ∘ (fun x => a • x.1 + b • x.2)))
    (hp.image _) hb (by linarith) (by
      intro z hz
      obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hu,hv⟩ := hC (x,y) hx
      have hu : x ∈ C := hu
      have hv : y ∈ C := hv
      have hw := hc hu hv ha hb h
      refine ⟨φ x,mem_image_of_mem _ hx,φ y,mem_image_of_mem _ hx,?_⟩
      simp only [Function.comp_apply,iso _ hu _ hw,iso _ hw _ hv,iso _ hu _ hv,e]
      constructor
      · rw [dist_eq_norm,dist_eq_norm,show x-(a • x+b • y) = b • (x-y) by
          rw [show a=1-b by linarith];module,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb]
      rw [dist_eq_norm,dist_eq_norm,show a • x+b • y-y = a • (x-y) by
        rw [show b=1-a by linarith];module,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha])
  rwa [e] at ht

theorem laws (disc : Disciplined A) :
    DiagonalPriceLawsOn C (fun S => Diagonal.cost A (S.image φ)) := by
  obtain ⟨P,he⟩ := disc
  refine ⟨fun _ _ h => Diagonal.mono_cost A (image_mono _ h),?_,synchronized φ iso hc A,?_,?_⟩
  · intro S U hw
    have h1 := P.join (A:=S.image φ) (B:=U.image φ) (hw.image φ)
      (image_mono _ inter_subset_left) (image_mono _ inter_subset_right)
    simp only [image_union]
    rw [he] at h1
    exact h1
  · intro a ha b hb
    rw [image_insert,image_singleton,Diagonal.pair,iso _ ha _ hb]
  intro a ha b hb c hq
  have ht := P.triangle (φ a) (φ b) (φ c)
  rw [he,iso _ ha _ hb,iso _ hb _ hq,iso _ hq _ ha] at ht
  rw [image_insert,image_insert,image_singleton]
  linarith only [ht]

omit iso hc in
theorem flat (K : Type) [Field K] : Flat K := by
  intro E X _ _ _ _ _ _ A ha C hc φ iso S hs sub
  rw [Width.price_of hs]
  exact flatDiagonalLaw (laws φ iso hc ha) hc S hs sub

end BOne.Cell
