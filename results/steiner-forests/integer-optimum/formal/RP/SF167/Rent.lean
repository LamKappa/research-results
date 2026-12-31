import RP.SF167.Pieces
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}


def peak (p : V → ℚ) (U : Finset V) : ℚ :=
  (insert 0 (U.image p)).max' (insert_nonempty _ _)
omit [DecidableEq V] [Fintype V] in
theorem peak_nn (p : V → ℚ) (U : Finset V) : 0 ≤ peak p U :=
  le_max' _ _ (mem_insert_self _ _)

omit [DecidableEq V] [Fintype V] in
theorem le_peak (p : V → ℚ) (hx : x ∈ U) : p x ≤ peak p U :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ hx))

omit [DecidableEq V] [Fintype V] in
theorem peak_le {t : ℚ} (h : 0 ≤ t) (hu : ∀ x ∈ U, p x ≤ t) : peak p U ≤ t := by
  apply max'_le
  intro u hv
  rcases mem_insert.mp hv with rfl|h'
  · exact h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h'
  exact hu _ hx

omit [DecidableEq V] [Fintype V] in
theorem peak_owner (hp : ∀ v, 0 ≤ p v) (hu : U.Nonempty) : ∃ v ∈ U, p v = peak p U := by
  obtain ⟨v,hv,hbest⟩ := exists_max_image _ p hu
  exact ⟨v,hv,le_antisymm (le_peak _ hv) (peak_le (hp _) hbest)⟩

omit [DecidableEq V] [Fintype V] in
theorem peak_one (p : V → ℚ) (hb : B ⊆ U) (hc : B.card ≤ 1) :
    ∑ i ∈ B, p i ≤ peak p U := by
  calc
    _ ≤ ∑ _ ∈ B, peak p U := sum_le_sum (fun _ hi => le_peak p (hb hi))
    _ = (B.card:ℚ) * peak p U := by simp
    _ ≤ _ := mul_le_of_le_one_left (peak_nn _ _) (by exact_mod_cast hc)

def rent (F : Finset E) (p : V → ℚ) := ∑ U ∈ g.parts F, peak p U
def independent (F : Finset E) (B : Finset V) := ∀ x ∈ B, ∀ y ∈ B, g.walk F x y → x=y

theorem nonempty_part (hu : U ∈ g.parts F) : U.Nonempty := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp hu
  exact ⟨v,g.block_self _ _⟩

theorem same_part (hu : U ∈ g.parts F) (hx : x ∈ U) (hy : y ∈ U) : g.walk F x y :=
  g.block_eq.mp (((g.eq_of_in_part hu x).mp hx).symm.trans ((g.eq_of_in_part hu y).mp hy))

theorem sum_parts (F : Finset E) (A : Finset V) (p : V → ℚ) :
    ∑ U ∈ g.parts F, (∑ x ∈ A ∩ U, p x) = ∑ x ∈ A, p x := by
  have he (U) (hu : U ∈ g.parts F) : A ∩ U = A.filter fun x => g.block F x = U := by
    ext x
    simp [g.eq_of_in_part hu,eq_comm]
  rw [← sum_fiberwise_of_maps_to (s:=A) (fun v _ => g.mem_parts F v) p]
  exact sum_congr rfl (fun U h => by rw [he U h])

theorem sum_all_parts (F : Finset E) (p : V → ℚ) :
    ∑ U ∈ g.parts F, (∑ x ∈ U, p x) = ∑ x, p x := by simpa using g.sum_parts F univ p

theorem rent_caps (p : V → ℚ) (hi : g.independent F B) :
    ∑ x ∈ B, p x ≤ g.rent F p := by
  rw [← g.sum_parts F]
  apply sum_le_sum
  intro U hu
  apply peak_one p inter_subset_right
  apply card_le_one.mpr
  intro x hx y hy
  exact hi _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1
    (g.same_part hu (mem_inter.mp hx).2 (mem_inter.mp hy).2)

theorem rent_selected (F : Finset E) (hp : ∀ v, 0 ≤ p v) :
    ∃ B, g.independent F B ∧ g.rent F p = ∑ v ∈ B, p v := by
  have hall (U : ↥(g.parts F)) := peak_owner hp (g.nonempty_part U.property)
  choose f hf using hall
  have hU (U : ↥(g.parts F)) : g.block F (f U) = U.val :=
    ((g.eq_of_in_part U.property (f U)).mp (hf U).1).symm
  let B := (g.parts F).attach.image f
  have hf' (U W : ↥(g.parts F)) (h : g.walk F (f U) (f W)) : U=W :=
    Subtype.ext ((hU U).symm.trans ((g.block_eq.mpr h).trans (hU W)))
  refine ⟨B,?_,?_⟩
  · intro x hx y hy hxy
    obtain ⟨U,_,rfl⟩ := mem_image.mp hx
    obtain ⟨W,_,rfl⟩ := mem_image.mp hy
    exact congrArg f (hf' U W hxy)
  · have hinj : Set.InjOn f (g.parts F).attach := by
      intro U _ W _ h
      exact hf' U W (by rw [h]; exact g.walk_self _ _)
    unfold rent B
    rw [sum_image hinj,← sum_attach]
    exact sum_congr rfl (fun U _ => (hf U).2.symm)

end
end R67.Net
