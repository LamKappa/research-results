import RP.SF165.Stop.Corridor

/-! Split all still-counted owners completely. Multiple directions at
the very same point are combined. This can only reduce the number of
charged ports. Their eligibility still has the full suffix property. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net R67.Split
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G R T K L H : Finset E} {i j e : E}
    {U W A B S X Y : Finset V} {x y z v : V} {p : V → ℚ} {rank : V → ℕ}
    {t b : ℚ} {o : Exposure} {a : Finset V → Crown V}

variable {w : E → ℚ} {m : Mesh} {n l : ℕ}

namespace Layer

def wide (g : Net V E D) (F : Finset E) (a : Finset V → Crown V) (m : Mesh) (n : ℕ) :=
  univ.filter fun x => m.time n < (a (g.block F x)).s

def sparse (g : Net V E D) (F : Finset E) (a : Finset V → Crown V) (m : Mesh) (n : ℕ) :=
  F.filter fun i => (a (g.block F (g.ends i).1)).s ≤ m.time n

def view (g : Net V E D) (F K : Finset E) (a : Finset V → Crown V) (m : Mesh) (n : ℕ) :=
  sparse g F a m n ∪ present g K m n

omit [DecidableEq V] in
theorem visible (g : Net V E D) (F K : Finset E) (a : Finset V → Crown V)
    (m : Mesh) (hn : n ≤ l) :
    view g F K a m n ⊆ view g F K a m l := by
  apply union_subset_union _ (present_next _ _ _ hn)
  exact fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
    (mem_filter.mp hi).2.trans (m.rising.monotone hn)⟩

theorem no_link (g : Net V E D) (F : Finset E) (a : Finset V → Crown V)
    (m : Mesh) (n : ℕ) :
    g.independent (sparse g F a m n) (wide g F a m n) := by
  intro x hx y _ hw
  have h₁ := (mem_filter.mp hx).2
  have he : g.closed (sparse g F a m n) (tag {x}) := by
    intro i hi
    obtain ⟨hf,hii⟩ := mem_filter.mp hi
    have ha : (g.ends i).1 ≠ x := fun h => h₁.not_ge (h ▸ hii)
    have hb : (g.ends i).2 ≠ x := by
      intro hh
      rw [g.block_eq.mpr (g.walk_edge hf),hh] at hii
      exact h₁.not_ge hii
    simp [tag,ha,hb]
  exact (mem_singleton.mp ((tagged.mp (g.walk_const hw he)).mp (mem_singleton_self _))).symm

theorem view_sub (hn : m.time n < (a U).s) :
    view g F K a m n ⊆ external g F K U := by
  apply union_subset_union _ (present_sub ..)
  intro i hi
  obtain ⟨he,hl⟩ := mem_filter.mp hi
  exact mem_sdiff.mpr ⟨he,fun h => hn.not_ge ((mem_filter.mp h).2 ▸ hl)⟩

variable [QCode V]

def order (p : V → ℚ) (a : Finset V → Crown V) (U : Finset V) :=
  toLex ((a U).s,toLex ((if (a U).s < (a U).b p U then 1 else 0 : ℕ),QCode.word U))

omit [Fintype V] in
theorem order_inj (p : V → ℚ) (a : Finset V → Crown V) :
    Function.Injective (order p a) := by
  intro U W hh
  exact QCode.sep (congrArg (fun t : ℚ ×ₗ (ℕ ×ₗ List ℚ) => (ofLex (ofLex t).2).2) hh)

omit [Fintype V] in
theorem above (h : order p a U < order p a W) : (a U).s ≤ (a W).s :=
  (Prod.Lex.lt_iff.mp h).elim (fun h => h.le) (fun h => h.1.le)

def eligible (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (m : Mesh) (n : ℕ) (x : V) :=
  ∃ y ∈ wide g F a m n, order p a (g.block F x) < order p a (g.block F y) ∧
    g.walk (view g F K a m n) x y

def availableAt (g : Net V E D) (F K : Finset E) (p : V → ℚ)
    (a : Finset V → Crown V) (m : Mesh) (n : ℕ) :=
  (wide g F a m n).filter (eligible g F K p a m n)

omit [QCode V] in
theorem through_view (h : Field g N F K p rank a t o w m) (n : ℕ) :
    through g F K p m n ⊆ view g F K a m n := by
  apply union_subset_union _ (Subset.refl _)
  exact fun e hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
    (h.s_cap (g.mem_parts _ _)).trans (mem_filter.mp hi).2⟩

variable (h : Field g N F K p rank a t o w m)
include h

theorem stronger (_hu : U ∈ g.parts F) (hw : W ∈ g.parts F)
    (ht : order p a U < order p a W) (hs : (a U).s < (a U).b p U) :
    (a U).s < peak p W := by
  rcases (above ht).eq_or_lt with he|hl
  · by_cases hh : (a W).s < (a W).b p W
    · exact he.trans_lt (hh.trans_le (h.b_cap hw))
    have hd := (Prod.Lex.le_iff.mp ht.le).resolve_left (not_lt.mpr he.ge)
    have he' := Prod.Lex.le_iff.mp hd.2
    simp [order,hs,hh] at he'
  exact hl.trans_le (h.s_cap hw)

theorem uncapped (hx : x ∈ availableAt g F K p a m n) :
    (a (g.block F x)).s = (a (g.block F x)).b p (g.block F x) := by
  obtain ⟨hx',y,_,ht,hw⟩ := mem_filter.mp hx
  have hU := g.mem_parts F x
  have hW := g.mem_parts F y
  apply le_antisymm (h.owners _ hU).s_le
  by_contra! hs
  have hne : g.block F x ≠ g.block F y := fun he => ht.ne (congrArg _ he)
  apply h.solo _ hU _ hW hne hs (stronger h hU hW ht hs)
  refine ⟨x,g.block_self _ _,y,g.block_self _ _,g.lift_walk hw ?_⟩
  apply union_subset_union (filter_subset _ _)
  have h₁ := (mem_filter.mp hx').2
  have hl := (Mesh.crossing (h.clip _ hU).1).mp h₁
  exact fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_le hl⟩

theorem earned (hx : x ∈ availableAt g F K p a m n) :
    (a (g.block F x)).b p (g.block F x) ≤ analysis g F K p a (g.block F x) x := by
  have he := uncapped h hx
  obtain ⟨hx',y,_,ht,hw⟩ := mem_filter.mp hx
  have hu := g.mem_parts F x
  have hv := g.mem_parts F y
  rw [← he]
  refine le_trans ?_ (le_max_left _ _)
  exact cross_bound g F K hu hv (fun eq => ht.ne (congrArg _ eq)) (g.block_self _ _)
    (g.block_self _ _) (g.lift_walk hw (view_sub (mem_filter.mp hx').2))
    ((above ht).trans (h.s_cap hv)) (h.s_cap hu) h.nn

theorem persists (hx : x ∈ availableAt g F K p a m n) (hn : n ≤ l)
    (hs : m.time l < (a (g.block F x)).b p (g.block F x)) :
    x ∈ availableAt g F K p a m l := by
  rw [← uncapped h hx] at hs
  obtain ⟨_,y,_,ht,hw⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hs⟩,y,
    mem_filter.mpr ⟨mem_univ _,hs.trans_le (above ht)⟩,ht,
    g.lift_walk hw (visible _ _ _ _ _ hn)⟩

end Layer

end
end R65.Stop
