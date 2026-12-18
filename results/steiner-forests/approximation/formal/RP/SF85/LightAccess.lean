import RP.SF85.NearVertices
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


def shortIn (H : Finset E) (x y : V) (c : ℚ) :=
  ∃ Q ⊆ H, g.walk Q x y ∧ g.bill Q ≤ c

variable {g}
omit [Fintype V] [DecidableEq V] in
theorem shortIn.symm (h : g.shortIn H x y c) : g.shortIn H y x c := by
  obtain ⟨Q,hs,hw,hb⟩ := h
  exact ⟨_,hs,g.walk_symm hw,hb⟩

omit [Fintype V] [DecidableEq V] in
theorem shortIn.trans (h : g.shortIn H x y c) (h1 : g.shortIn H y v c') :
    g.shortIn H x v (c+c') := by
  obtain ⟨Q,hs,hw,hb⟩ := h
  obtain ⟨T,ht,ha,hd⟩ := h1
  exact ⟨_,union_subset hs ht,g.walk_trans (g.lift_walk hw subset_union_left)
    (g.lift_walk ha subset_union_right),(g.union_le _ _).trans (add_le_add hb hd)⟩

omit [Fintype V] [DecidableEq V] in
theorem shortIn.mono (h : g.shortIn H x y c) (he : c ≤ z) :
    g.shortIn H x y z := by
  obtain ⟨Q,hs,hw,hb⟩ := h
  exact ⟨_,hs,hw,hb.trans he⟩

omit [Fintype V] [DecidableEq V] in
theorem shortIn.more (h : g.shortIn H x y c) (he : H ⊆ F) :
    g.shortIn F x y c := by
  obtain ⟨Q,hs,hw,hb⟩ := h
  exact ⟨_,hs.trans he,hw,hb⟩

omit [Fintype V] [DecidableEq V] in
theorem shortIn.base (h : g.shortIn H x y c) : g.within x y c := by
  obtain ⟨Q,_,hw,hb⟩ := h
  exact ⟨_,hw,hb⟩

variable (g)
omit [Fintype V] [DecidableEq V] in
theorem short_self (H : Finset E) (x : V) (hz : 0 ≤ z) : g.shortIn H x x z :=
  ⟨_,empty_subset _,g.walk_self ∅ x,(g.bill_empty).trans_le hz⟩

def nearRoot (H : Finset E) (U : Finset V) (x : V) (c : ℚ) :=
  ∃ y ∈ U, g.shortIn H x y c

structure Separated (H : Finset E) (U : Finset V) (N K : Finset ι)
    (r : ι → V) (radius : ι → ℚ) : Prop where
  sub : K ⊆ N
  noRoot : ∀ b ∈ K, ¬g.nearRoot H U (r b) (radius b)
  far : ∀ b ∈ K, ∀ t ∈ K, b ≠ t → ¬g.shortIn H (r b) (r t) (radius b + radius t)
  close : ∀ b ∈ N, g.nearRoot H U (r b) (radius b) ∨
    ∃ t ∈ K, radius t ≤ radius b ∧ g.shortIn H (r b) (r t) (radius b + radius t)

omit [Fintype V] [DecidableEq V] in
theorem separate_greedy (H : Finset E) (U : Finset V) (r : ι → V) (radius : ι → ℚ)
    (N : Finset ι) (hn : ∀ b ∈ N, 0 ≤ radius b) : ∃ K, g.Separated H U N K r radius := by
  induction N using Finset.strongInductionOn with
  | _ N ih =>
    rcases N.eq_empty_or_nonempty with h0|hp
    · subst N; exact ⟨∅,Subset.refl _,by simp,by simp,by simp⟩
    obtain ⟨b,hb,hmax⟩ := exists_max_image N radius hp
    obtain ⟨K,h⟩ := ih (N.erase b) (erase_ssubset hb) (fun _ h => hn _ (mem_erase.mp h).2)
    have hs := h.sub.trans (erase_subset _ _)
    by_cases he : g.nearRoot H U (r b) (radius b) ∨
        ∃ t ∈ K, g.shortIn H (r b) (r t) (radius b + radius t)
    · refine ⟨K,hs,h.noRoot,h.far,?_⟩
      intro i hi
      by_cases hne : i=b
      · subst i
        rcases he with he|⟨t,ht,hd⟩
        · exact .inl he
        exact .inr ⟨_,ht,hmax _ (hs ht),hd⟩
      exact h.close i (mem_erase.mpr ⟨hne,hi⟩)
    push Not at he
    refine ⟨insert b K,insert_subset hb hs,?_,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact he.1
      exact h.noRoot _ hi
    · intro i hi j hj hne
      rcases mem_insert.mp hi with h1|h1 <;> rcases mem_insert.mp hj with h2|h2
      · exact (hne (h1.trans h2.symm)).elim
      · rw [h1]; exact he.2 _ h2
      · rw [h2,add_comm]; exact fun h0 => he.2 _ h1 h0.symm
      exact h.far _ h1 _ h2 hne
    intro i hi
    by_cases hne : i=b
    · subst i
      exact .inr ⟨_,mem_insert_self _ _,le_rfl,g.short_self _ _ (add_nonneg (hn _ hb) (hn _ hb))⟩
    rcases h.close i (mem_erase.mpr ⟨hne,hi⟩) with h'|⟨t,ht,ht',h0⟩
    · exact .inl h'
    exact .inr ⟨t,mem_insert_of_mem ht,ht',h0⟩

end
end R85.Net

