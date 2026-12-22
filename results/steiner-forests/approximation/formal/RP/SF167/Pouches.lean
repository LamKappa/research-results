import RP.SF167.Limits
namespace R67
open Finset
noncomputable section

abbrev Width := Fin Sweep.width
abbrev Pouch (D : Type) := Width → D
def center : Width := ⟨0,Sweep.width_pos⟩
def packSize (_ : Unit := ()) : ℚ := Sweep.width

theorem pack_pos : 0<packSize := Nat.cast_pos.mpr Sweep.width_pos
theorem pack_one : 1 ≤ packSize := Nat.one_le_cast.mpr Sweep.width_pos
theorem width_size : Fintype.card Width=Sweep.width := Fintype.card_fin _

/- A packet is a list of actual request IDs padded using any member.
The output size is a constant independent of the input instance. -/
namespace Pouch
variable {D I : Type} [DecidableEq D]
def items (a : Pouch D) := univ.image a
def collected (f : I → Pouch D) (S : Finset I) := S.biUnion fun i => items (f i)

theorem has (a : Pouch D) (j : Width) : a j ∈ items a := mem_image_of_mem _ (mem_univ _)
theorem bulk (a : Pouch D) : (items a).card ≤ Sweep.width := card_image_le.trans (by simp)
theorem elements (f : I → Pouch D) (S : Finset I) :
    (collected f S).card ≤ S.card * Sweep.width :=
  card_biUnion_le_card_mul _ _ _ (fun _ _ => bulk _)
theorem single (d : D) : items (fun _ => d)={d} := by
  ext x
  rw [items,mem_image,mem_singleton]
  exact ⟨fun h => by obtain ⟨i,_,he⟩ := h; exact he.symm,
    fun h => ⟨center,mem_univ _,h.symm⟩⟩

theorem enters {f : I → Pouch D} {S : Finset I} {d : D} :
    d ∈ collected f S ↔ ∃ i ∈ S,∃ j : Width,f i j=d := by
  simp [collected,items]

theorem collected_mono {f : I → Pouch D} {S T : Finset I} (h : S ⊆ T) :
    collected f S ⊆ collected f T :=
  biUnion_subset_biUnion_of_subset_left _ h

variable [QCode D]
def fill (fallback : D) (H : Finset D) : Pouch D :=
  fun i => H.serial[i.val]?.getD fallback

theorem values {H : Finset D} {a : D} (ha : a ∈ H) (hb : H.card ≤ Sweep.width) :
    items (fill a H)=H := by
  ext d
  rw [items,mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    unfold fill
    by_cases h : i.val < H.serial.length
    · rw [List.getElem?_eq_getElem h]
      exact mem_serial.mp (List.getElem_mem _)
    rw [List.getElem?_eq_none (le_of_not_gt h)]
    exact ha
  intro h
  obtain ⟨j,hj,hd⟩ := List.mem_iff_getElem.mp (mem_serial.mpr h)
  have hj' : j < Sweep.width := by rw [length_serial] at hj;omega
  refine ⟨⟨j,hj'⟩,mem_univ _,?_⟩
  change H.serial[j]?.getD a=d
  rw [List.getElem?_eq_getElem hj]
  exact hd

end Pouch

/-- Internal accuracy absorbs the replicated endpoint count. -/
def prec (_ : Unit := ()) : ℚ := ε/(100*packSize)
theorem prec_pos : 0 < prec := div_pos (by norm_num [ε]) (mul_pos (by norm_num) pack_pos)
theorem prec_eq : 100*prec*packSize=ε := by
  have h := pack_pos
  unfold prec
  field_simp
theorem prec_le : prec ≤ ε := by
  have h := mul_le_mul_of_nonneg_left pack_one prec_pos.le
  linarith only [h,prec_eq,prec_pos]
theorem prec_small : prec ≤ 1 := prec_le.trans (by norm_num [ε])
end
end R67
