import RP.SF167.Exposure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Field.ZMod
/-! Finite binary row spaces. We use dimensions over ZMod 2.
All indices are allowed to repeat the same physical row. -/
namespace R67
noncomputable section
open Finset Module Submodule
variable {M N I : Type} [AddCommGroup M] [Module Bit M] [AddCommGroup N] [Module Bit N]

def rows (v : I → M) (S : Finset I) := Submodule.span Bit (v '' (↑S : Set I))
abbrev dim (U : Submodule Bit M) := finrank Bit U
def one (x : M) := Submodule.span Bit ({x} : Set M)

theorem row_mem (v : I → M) {i : I} {S : Finset I} (h : i ∈ S) : v i ∈ rows v S :=
  subset_span ⟨i,h,rfl⟩

theorem rows_le {v : I → M} {S : Finset I} {U : Submodule Bit M} :
    rows v S ≤ U ↔ ∀ i ∈ S, v i ∈ U := by
  rw [rows,span_le]
  constructor
  · exact fun h i hi => h ⟨i,hi,rfl⟩
  · rintro h _ ⟨i,hi,rfl⟩
    exact h i hi

theorem rows_mono {S T : Finset I} (v : I → M) (h : S ⊆ T) : rows v S ≤ rows v T :=
  rows_le.mpr fun _ hi => row_mem v (h hi)

@[simp] theorem rows_empty (v : I → M) : rows v ∅ = ⊥ := by simp [rows]
theorem rows_insert [DecidableEq I] (v : I → M) (i : I) (S : Finset I) :
    rows v (insert i S) = one (v i) ⊔ rows v S := by
  rw [rows,coe_insert,Set.image_insert_eq,span_insert]
  rfl

theorem rows_union [DecidableEq I] (v : I → M) (S T : Finset I) :
    rows v (S ∪ T) = rows v S ⊔ rows v T := by
  simp [rows,Set.image_union,span_union]

theorem map_rows (L : M →ₗ[Bit] N) (v : I → M) (S : Finset I) :
    (rows v S).map L = rows (L ∘ v) S := by
  simp only [rows,map_span,Set.image_image,Function.comp_def]

theorem row_sum_iff {v : I → M} {S : Finset I} {x : M} :
    x ∈ rows v S ↔ ∃ c : ↥S → Bit, ∑ i : ↥S, c i • v i = x :=
  mem_span_image_finset_iff_exists_fun Bit

theorem sum_rows (S : Finset I) (v : I → M) (c : I → Bit) :
    ∑ i ∈ S, c i • v i ∈ rows v S :=
  sum_mem fun _ hi => Submodule.smul_mem _ _ (row_mem _ hi)

theorem dim_rows_le (v : I → M) (S : Finset I) : dim (rows v S) ≤ S.card := by
  have he : v '' (↑S : Set I) = Set.range (fun i : ↥S => v i) := by ext; simp
  rw [rows,he]
  exact (finrank_range_le_card (R:=Bit) (fun i : ↥S => v i)).trans_eq (Fintype.card_coe S)

theorem one_mem (x : M) : x ∈ one x := subset_span (Set.mem_singleton _)
theorem one_le {x : M} {U : Submodule Bit M} : one x ≤ U ↔ x ∈ U :=
  span_singleton_le_iff_mem _ _

variable [FiniteDimensional Bit M]
theorem dim_mono {S T : Submodule Bit M} (h : S ≤ T) : dim S ≤ dim T := finrank_mono h
theorem dim_sup_le (S T : Submodule Bit M) : dim (S ⊔ T) ≤ dim S + dim T :=
  (Nat.le_add_right _ _).trans_eq (finrank_sup_add_finrank_inf_eq S T)

omit [FiniteDimensional Bit M] in
theorem dim_one_le (x : M) : dim (one x) ≤ 1 := by
  have h := dim_rows_le (fun _ : Unit => x) (univ : Finset Unit)
  have e : (fun _ : Unit => x) '' (↑(univ : Finset Unit) : Set Unit) = {x} := by
    ext a; simp
  rw [rows,e] at h
  simpa [one] using h

theorem dim_inc {U : Submodule Bit M} {x : M} (hx : x ∉ U) :
    dim (one x ⊔ U) = dim U + 1 := by
  have hu : U < one x ⊔ U := lt_of_le_not_ge le_sup_right
    (fun hn => hx (one_le.mp (le_trans le_sup_left hn)))
  have h1 := finrank_lt_finrank_of_lt hu
  have h2 := dim_sup_le (one x) U
  have h3 := dim_one_le x
  unfold dim at *
  omega

omit [FiniteDimensional Bit M] in
theorem dim_transport {L : M →ₗ[Bit] N} {U : Submodule Bit M}
    (h : ∀ x ∈ U, L x = 0 → x = 0) : dim (U.map L) = dim U := by
  have inj : Function.Injective (L.comp U.subtype) := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h _ (U.sub_mem x.property y.property)
    rw [map_sub,sub_eq_zero]
    exact he
  have out := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_comp,range_subtype] at out
  exact out

/-- When projected modulo G, the dimension of X counts its independent
directions beyond G. -/
theorem dim_quot (G X : Submodule Bit M) :
    dim (X.map G.mkQ) + dim G = dim (X ⊔ G) := by
  have h := LinearMap.finrank_range_add_finrank_ker (G.mkQ.comp X.subtype)
  rw [LinearMap.range_comp,range_subtype,LinearMap.ker_comp,ker_mkQ] at h
  have he : dim (G.comap X.subtype) = dim (X ⊓ G) := by
    have hi : Function.Injective (X.subtype.comp (G.comap X.subtype).subtype) :=
      Subtype.val_injective.comp Subtype.val_injective
    have hr := LinearMap.finrank_range_of_inj hi
    rw [LinearMap.range_comp,range_subtype] at hr
    have hm : (G.comap X.subtype).map X.subtype = X ⊓ G := by
      ext x
      rw [Submodule.mem_map,Submodule.mem_inf]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.property,hy⟩
      · rintro ⟨hx,hg⟩
        exact ⟨⟨x,hx⟩,hg,rfl⟩
    rw [hm] at hr
    exact hr.symm
  have h2 := finrank_sup_add_finrank_inf_eq X G
  unfold dim at *
  omega

end
end R67
