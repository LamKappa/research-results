import RP.SF85.Wood
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}


omit [DecidableEq V] [Fintype V] in
/-- On a forest, an edge's mask coefficient is exactly its path test. -/
theorem on_path {z : E → Bit} (hf : g.forest F) (hi : i ∈ F)
    (hz : ∀ l : V → Bit, l x-l y = ∑ j ∈ F, g.jump l j * z j) :
    i ∈ g.path F x y ↔ z i ≠ 0 := by
  have he (l) (hc : g.closed (F.erase i) l) : l x-l y = g.jump l i * z i := by
    rw [hz l,sum_eq_single_of_mem i hi]
    intro j hj hne
    rw [jump,hc _ (mem_erase.mpr ⟨hne,hj⟩),sub_self,zero_mul]
  constructor
  · intro hy h0
    apply (g.in_path.mp hy).2
    apply g.walk_iff_cut.mpr
    intro l hl
    exact sub_eq_zero.mp (by rw [he _ hl,h0,mul_zero])
  · intro hn
    refine g.in_path.mpr ⟨hi,fun h => hn ?_⟩
    obtain ⟨l,hl,hj⟩ := g.forest_test hf hi
    have hh := he l hl
    rw [hj,one_mul,g.walk_const h hl,sub_self] at hh
    exact hh.symm

omit [DecidableEq V] [Fintype V] in
theorem path_formula (hf : g.forest F) (hw : g.walk F x y) (l : V → Bit) :
    l x - l y = ∑ i ∈ g.path F x y, g.jump l i := by
  obtain ⟨z,hz⟩ := g.walk_routes (P:=∅) (F:=F) (x:=x) (y:=y) (by simpa using hw)
  have hh (l : V → Bit) := hz l (by simp [closed])
  rw [hh l,path,sum_filter]
  apply sum_congr rfl
  intro i hi
  have he := g.on_path hf hi hh
  rw [in_path,and_iff_right hi] at he
  simp only [he]
  rcases bit_cases (z i) with h|h <;> simp [h]

omit [DecidableEq V] [Fintype V] in
theorem path_walk (hf : g.forest F) (hw : g.walk F x y) :
    g.walk (g.path F x y) x y := by
  apply g.walk_iff_cut.mpr
  intro l hl
  apply sub_eq_zero.mp
  rw [g.path_formula hf hw]
  exact sum_eq_zero (fun i hi => sub_eq_zero.mpr (hl i hi))

omit [DecidableEq V] [Fintype V] in
theorem path_iff (hf : g.forest F) (h : g.walk F x y) (ht : T ⊆ F) :
    g.walk T x y ↔ g.path F x y ⊆ T :=
  ⟨fun hw => g.path_min hw ht,fun hs => g.lift_walk (g.path_walk hf h) hs⟩

omit [DecidableEq V] [Fintype V] in
theorem test_path (hf : g.forest F) (hw : g.walk F x y)
    (hc : g.closed (F.erase i) l) (hj : g.jump l i ≠ 0) :
    i ∈ g.path F x y ↔ l x ≠ l y := by
  constructor
  · intro hi hxy
    apply hj
    have he := g.path_formula hf hw l
    rw [hxy,sub_self,sum_eq_single_of_mem i hi] at he
    · exact he.symm
    intro j hj' hne
    exact sub_eq_zero.mpr (hc j (mem_erase.mpr ⟨hne,g.path_sub _ _ _ hj'⟩))
  · intro h
    refine g.in_path.mpr ⟨?_,fun hh => h (g.walk_const hh hc)⟩
    by_contra hn
    rw [erase_eq_of_notMem hn] at hc
    exact h (g.walk_const hw hc)

omit [DecidableEq V] [Fintype V] in
theorem wood_path {rowsF : E → Mask D} {d : D}
    (hf : g.Minimal P F) (ho : g.Wood P F H)
    (hr : g.Routing P F rowsF) (hi : i ∈ F) :
    i ∈ g.path H (g.ask d).1 (g.ask d).2 ↔ rowsF i d ≠ 0 := by
  obtain ⟨l,hp,hc,hj,_⟩ := g.min_cut hf hi
  have he := g.unique_row hr hi hp (by rw [hj];exact one_ne_zero)
    (fun e he hne => sub_eq_zero.mpr (hc _ (mem_erase.mpr ⟨hne,he⟩)))
  have hh : g.closed (H.erase i) l := by
    intro e h
    obtain ⟨hne,he⟩ := mem_erase.mp h
    exact (mem_union.mp (ho.sub he)).elim (hp e) (fun hm => hc e (mem_erase.mpr ⟨hne,hm⟩))
  rw [g.test_path ho.acyclic (ho.all _ _ (hf.serves d)) hh (ne_zero_of_eq_one hj),
    ← he,sig,Ne,Ne,sub_eq_zero]

end
end R85.Net

