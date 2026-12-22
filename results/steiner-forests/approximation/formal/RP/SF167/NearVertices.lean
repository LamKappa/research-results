import RP.SF167.Closest
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

variable {A₀ : Finset D} {d₀ : D}
variable {W W' : Finset (V × V)}

variable {ι : Type} {N K L : Finset ι} {b t : ι} {r : ι → V} {y₀ m : ι → ℚ} {z c c' d' : ℚ}


def within (x y : V) (c : ℚ) := ∃ T, g.walk T x y ∧ g.bill T ≤ c

variable {g}
omit [Fintype V] [DecidableEq V] in
theorem within.nn (h : g.within x y c) : 0 ≤ c := by
  obtain ⟨T,_,ht⟩ := h
  exact (g.bill_nn T).trans ht

omit [Fintype V] [DecidableEq V] in
theorem within.symm (h : g.within x y c) : g.within y x c := by
  obtain ⟨T,hw,ht⟩ := h
  exact ⟨T,g.walk_symm hw,ht⟩

omit [Fintype V] [DecidableEq V] in
theorem within.mono (h : g.within x y c) (he : c ≤ z) : g.within x y z := by
  obtain ⟨T,hw,ht⟩ := h
  exact ⟨T,hw,ht.trans he⟩

omit [Fintype V] [DecidableEq V] in
theorem within.link (h : g.within x y c) : Parcel.Link g x y (R67.p*c) := by
  obtain ⟨T,hw,ht⟩ := h
  exact ⟨T,hw,mul_le_mul_of_nonneg_left ht p_pos.le⟩

omit [Fintype V] [DecidableEq V] in
theorem within.trans (h : g.within x y c) (h' : g.within y v c') :
    g.within x v (c+c') := by
  obtain ⟨T,hw,ht⟩ := h
  obtain ⟨R,hv,hr⟩ := h'
  exact ⟨T ∪ R,g.walk_trans (g.lift_walk hw subset_union_left) (g.lift_walk hv subset_union_right),
    (g.union_le _ _).trans (add_le_add ht hr)⟩

variable (g)
omit [Fintype V] [DecidableEq V] in
theorem within_self (x : V) : g.within x x 0 := ⟨∅,g.walk_self _ _,by simp⟩

end
end R67.Net
