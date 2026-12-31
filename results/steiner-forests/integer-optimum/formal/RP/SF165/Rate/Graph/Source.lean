import RP.SF165.Rate.Graph.Connected
import RP.SF167.Measurement

/-! The comparison graph is derived from a real routed completion. We first
restrict the names exactly as in Guard.limited, then keep one representative
of each nonzero word. Full physical IDs remain available through the image
equality. No assumption that the projected graph is connected is required. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical

section
variable {M N X I : Type} [AddCommGroup M] [Module Bit M] [AddCommGroup N] [Module Bit N]
   [Fintype I] {a b : I → X} {v : I → M} {L : M →ₗ[Bit] N}

theorem reflect_code (hin : Function.Injective L) (h : PotentialCode (L ∘ v) a b) :
    PotentialCode v a b := by
  have hker (x : I → Bit) : x ∈ (combine (L ∘ v)).ker ↔ x ∈ (combine v).ker := by
    rw [LinearMap.mem_ker,LinearMap.mem_ker,← map_eq_zero_iff L hin]
    change (∑ i, x i • L (v i)) = 0 ↔ L (∑ i, x i • v i) = 0
    rw [map_sum]
    simp only [map_smul]
  exact ⟨fun t => (hker _).mp (h.forward t),
    fun w hw => h.backward w ((hker _).mpr hw)⟩
end

variable {V E D : Type} [DecidableEq E] [DecidableEq D] [Fintype V]
  {g : Net V E D} {P F A : Finset E} {s : E → Mask D}

abbrev labels (R : Finset D) (s : E → Mask D) (A : Finset E) (e : ↥A) :=
  clip R (s e.val)

theorem representative_code (hm : g.Minimal P F) (hr : g.Routing P F s) (R : Finset D)
    (ha : A ⊆ pool R F s) (hi : Set.InjOn (clip R ∘ s) A) :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (H : Ends X ↥A),
      Code H (labels R s A) := by
  let G := limited R g
  let J := pool R F s
  let v := clip R ∘ s
  let X := {l : V → Bit // G.admissibleTag P J A ∅ l} → Bit
  let H : Ends X ↥A := ⟨fun e => G.colorCode P J A ∅ (G.ends e.val).1,
    fun e => G.colorCode P J A ∅ (G.ends e.val).2⟩
  let L := (rows v ∅).mkQ
  have h₀ : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    simp [L]
  have h₁ : PotentialCode (L ∘ labels R s A) H.a H.b :=
    G.user_code (minimal R hm hr) (routing R hr) ha (empty_subset _) (disjoint_empty_right _)
  obtain ⟨K,hk,hc⟩ := H.coalesce (reflect_code h₀ h₁)
  refine ⟨X,inferInstance,inferInstance,K,hk,fun i => (mem_filter.mp (ha i.property)).2,?_,hc⟩
  intro i j he
  exact Subtype.ext (hi i.property j.property he)

theorem physical_code (hm : g.Minimal P F) (hr : g.Routing P F s) (R : Finset D) :
    ∃ A ⊆ pool R F s,
      A.image (clip R ∘ s) = (pool R F s).image (clip R ∘ s) ∧
      ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (H : Ends X ↥A),
        Code H (labels R s A) := by
  have hs : Set.SurjOn (clip R ∘ s) (pool R F s) ↑((pool R F s).image (clip R ∘ s)) :=
    fun _ hi => mem_image.mp hi
  obtain ⟨A,ha,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  exact ⟨A,ha,he,representative_code hm hr R ha hi⟩

end
end R65.Rate.Graph
