import RP.SF165.Ledger.Occupants

namespace R65.Ledger
noncomputable section
open R67 R67.Era Finset R65.Public R65.Public.Meter
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ}
    {T : Finset (Era V E)} {r q : Era V E} {U W J K C S : Finset V} {x y : V} {d : D}
    {m : V → ℚ} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}
    {Z : Finset (TrialID V E)}


def direct (g : Net V E D) (P F : Finset E) (r : Era V E) (U : Finset V) : Finset V :=
  if hz : ∃ x ∈ r.names, x ∈ U then g.block (P ∪ F) hz.choose else ∅

variable (c : Public.Scene g P F h S m ρ Y T Z)
include c

theorem speaks (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    ∃ x ∈ r.names,x ∈ U := by
  obtain ⟨d,hd⟩ := user hu
  obtain ⟨hw,he⟩ := (on_row hu).mp hd
  obtain ⟨x,hx,hp,_⟩ := local_end (c.clock.sound _ hr) hw he
  obtain ⟨y,hy,hxy⟩ := (c.clock.sound _ hr).1.full _ hp
  refine ⟨y,hy,(g.eq_of_in_part (parent_part hu) _).mpr ?_⟩
  exact ((g.eq_of_in_part (parent_part hu) _).mp hx).trans (g.block_eq.mpr hxy)

theorem directly (hr : r ∈ T) (hu : U ∈ g.active r.old) (hx : x ∈ r.names) (he : x ∈ U) :
    direct g P F r U = g.block (P ∪ F) x := by
  have hz := speaks c hr hu
  rw [direct,dite_eq_left hz]
  exact congrArg _ ((c.clock.sound _ hr).1.sep _ hz.choose_spec.1 _ hx
    (g.same_part (parent_part hu) hz.choose_spec.2 he))

theorem speaker (hr : r ∈ T) (hu : U ∈ g.active r.old) :
    direct g P F r U ∈ owners g P F (word g U) := by
  obtain ⟨x,hx,he⟩ := speaks c hr hu
  have hm := c.in_row hr (g.mem_parts (P ∪ F) x) (g.block_self _ _) hx
  rw [←(g.eq_of_in_part (parent_part hu) _).mp he] at hm
  rw [directly c hr hu hx he]
  exact (mem_filter.mp hm).2

theorem top_place (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ht : Top g ρ r d) (hd : word g U d ≠ 0) :
    direct g P F r U = g.target P F d := by
  have hn (x : V) (he : g.block r.old x = U) (hx : Public.beside g x d) : direct g P F r U = g.target P F d := by
    have hU : x ∈ U := he ▸ g.block_self _ _
    exact (directly c hr hu (c.taking hr ht hx) hU).trans (component c.served hx)
  rcases mem_insert.mp ((on_row hu).mp hd).2 with hp|hp
  · exact hn _ hp.symm (.inl rfl)
  exact hn _ (mem_singleton.mp hp).symm (.inr rfl)

theorem exact_places (hr : r ∈ T) (hJ : J ∈ presentOwners g P F r C) :
    ((localRows g r C).filter fun U => direct g P F r U = J).card = heldAt r J := by
  have hj := present_part hJ
  have hi : g.independent r.old (r.names ∩ J) := fun _ hx _ hy hw =>
    (c.clock.sound _ hr).1.sep _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1 hw
  rw [heldAt,←g.independent_card hi]
  congr 1
  ext U
  constructor
  · rintro hh
    obtain ⟨hu,he⟩ := mem_filter.mp hh
    obtain ⟨x,hx,hx'⟩ := speaks c hr (mem_filter.mp hu).1
    rw [directly c hr (mem_filter.mp hu).1 hx hx'] at he
    exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hx,(g.eq_of_in_part hj _).mpr he.symm⟩,
      ((g.eq_of_in_part (parent_part (mem_filter.mp hu).1) _).mp hx').symm⟩
  rintro hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨hx,hj'⟩ := mem_inter.mp hx
  have hp := c.in_row hr hj hj' hx
  exact mem_filter.mpr ⟨rows_in c.clock hr hJ hp,
    (directly c hr (mem_filter.mp hp).1 hx (g.block_self _ _)).trans
      ((g.eq_of_in_part hj _).mp hj').symm⟩

theorem voice_sum (hr : r ∈ T) (C : Finset V) (f : Finset V → ℚ) :
    (∑ U ∈ localRows g r C,f (direct g P F r U)) =
      ∑ J ∈ presentOwners g P F r C,(heldAt r J:ℚ)*f J := by
  have hm : ∀ U ∈ localRows g r C,direct g P F r U ∈ presentOwners g P F r C :=
    fun _ hu => local_person c.clock hr hu (speaker c hr (mem_filter.mp hu).1)
  rw [←sum_fiberwise_of_maps_to hm (fun U => f (direct g P F r U))]
  apply sum_congr rfl
  intro J hj
  rw [sum_congr rfl (g:=fun _ => f J) (fun _ h' => congrArg f (mem_filter.mp h').2),
    sum_const,nsmul_eq_mul,exact_places c hr hj]

end
end R65.Ledger
