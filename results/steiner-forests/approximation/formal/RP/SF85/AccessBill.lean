import RP.SF85.LightAccess
namespace R85.Net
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
variable {s : ι → V} {radius : ι → ℚ} {α : ℚ}


def surroundings (H : Finset E) (x : V) (c : ℚ) :=
  H.filter fun e => g.shortIn H x (g.ends e).1 c ∨ g.shortIn H x (g.ends e).2 c

theorem surroundings_reach (hc : g.bill (g.surroundings H x c) ≤ c)
    (hw : g.walk H x y) : g.shortIn H x y c := by
  let F := g.surroundings H x c
  let B := g.block F x
  have hs : F ⊆ H := filter_subset _ _
  have he (v) (hv : v ∈ B) : g.shortIn H x v c :=
    ⟨_,hs,g.walk_symm (g.in_block.mp hv),hc⟩
  have ht : g.closed H (tag B) := by
    intro e hem
    by_cases h : e ∈ F
    · exact g.const_part (g.mem_parts F x) _ h
    have h1 : (g.ends e).1 ∉ B := fun hv => h (mem_filter.mpr ⟨hem,.inl (he _ hv)⟩)
    have h2 : (g.ends e).2 ∉ B := fun hv => h (mem_filter.mpr ⟨hem,.inr (he _ hv)⟩)
    simp [tag,h1,h2]
  exact he _ ((tagged.mp (g.walk_const hw ht)).mp (g.block_self F x))

variable {g}
omit [Fintype V] [DecidableEq V] in
theorem Separated.unique (h : g.Separated H U N K r radius) (x : V) :
    (K.filter fun b => g.shortIn H (r b) x (radius b)).card ≤ 1 := by
  apply card_le_one.mpr
  intro b hb t ht
  obtain ⟨hb,h1⟩ := mem_filter.mp hb
  obtain ⟨ht,h2⟩ := mem_filter.mp ht
  by_contra hn
  exact h.far _ hb _ ht hn (h1.trans h2.symm)

omit [Fintype V] [DecidableEq V] in
theorem Separated.multiplicity (h : g.Separated H U N K r radius) (e : E) :
    (K.filter fun b => g.shortIn H (r b) (g.ends e).1 (radius b) ∨
      g.shortIn H (r b) (g.ends e).2 (radius b)).card ≤ 2 := by
  rw [filter_or]
  exact (card_union_le _ _).trans (Nat.add_le_add (h.unique _) (h.unique _))

omit [Fintype V] [DecidableEq V] in
theorem Separated.total (h : g.Separated H U N K r radius) :
    ∑ b ∈ K, g.bill (g.surroundings H (r b) (radius b)) ≤ 2*g.bill H := by
  unfold surroundings bill
  simp only [sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro e _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.multiplicity e) (g.nn e)

theorem Separated.bound (h : g.Separated H U N K r radius)
    (hw : ∀ b ∈ N, g.connectedTo H U (r b)) :
    ∑ b ∈ K, radius b ≤ 2*g.bill H := by
  refine le_trans (sum_le_sum ?_) h.total
  intro b hb
  obtain ⟨x,hx,h1⟩ := hw _ (h.sub hb)
  exact (not_le.mp fun he => h.noRoot b hb ⟨_,hx,g.surroundings_reach he h1⟩).le


end
end R85.Net

