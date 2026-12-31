import RP.SF165.Public.Opening

namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode Tempo.Sweep
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {g : Net V E D} {P Q I F : Finset E} {h : History E} {s t : ℚ}
  {w : E → ℚ} {x y z : V} {d e f : D} {S U B : Finset V} {i : E}
  {l : List (Line E)} {ρ : D → ℕ} {p : V → ℚ}

variable {k : V → ℕ}
open Stop
structure Hold (S : Finset V) (p : V → ℚ) (k : V → ℕ) (U : Finset V)
    (a : Crown V) : Prop where
  head : a.v ∈ U ∧ p a.v = peak p U
  active : 0 < peak p U →
    a.j ∈ U.erase a.v ∧ p a.j = a.b p U ∧
    a.u ∈ U.erase a.v ∧ a.u ∈ S ∧ 0 < p a.u ∧ k a.v ≤ k a.u ∧
    (p a.u < a.b p U → k a.j ≤ k a.u)
  maximal : ∀ z ∈ U.erase a.v, z ∈ S → k a.v ≤ k z → p z ≤ p a.u

omit [Fintype V] in
theorem hold (hp : ∀ x,0 ≤ p x) (hS : ∀ x, x ∈ S ↔ 0 < p x) (hu : U.Nonempty)
    (hm : ∀ v ∈ U, v ∈ S → ∃ z ∈ U.erase v, z ∈ S ∧ k v ≤ k z) :
    ∃ a : Crown V, Hold S p k U a := by
  obtain ⟨v,hv,he⟩ := peak_owner hp hu
  by_cases ht : 0 < peak p U
  · obtain ⟨z,hz,hs,hk⟩ := hm v hv ((hS _).mpr (he.symm ▸ ht))
    obtain ⟨j,hj,hb⟩ := peak_owner hp (show (U.erase v).Nonempty from ⟨z,hz⟩)
    let M := (U.erase v).filter fun y => y ∈ S ∧ k v ≤ k y
    have hz' : z ∈ M := mem_filter.mpr ⟨hz,hs,hk⟩
    obtain ⟨u,hu',hb'⟩ := exists_max_image M p ⟨_,hz'⟩
    obtain ⟨hu'',hs',hk'⟩ := mem_filter.mp hu'
    refine ⟨⟨v,j,u,0,0⟩,⟨hv,he⟩,fun _ =>
      ⟨hj,hb,hu'',hs',(hS _).mp hs',hk',?_⟩,?_⟩
    · change p u < peak p (U.erase v) → k j ≤ k u
      intro hl
      have hl' := hl.trans_eq hb.symm
      by_contra! hn
      exact hl'.not_ge (hb' j (mem_filter.mpr
        ⟨hj,(hS _).mpr ((hp _).trans_lt hl'),hk'.trans hn.le⟩))
    · exact fun z hz hS hk => hb' z (mem_filter.mpr ⟨hz,hS,hk⟩)
  · refine ⟨⟨v,v,v,0,0⟩,⟨hv,he⟩,fun h => (ht h).elim,?_⟩
    intro z hz hs _
    exact (ht (((hS _).mp hs).trans_le (le_peak p (mem_erase.mp hz).2))).elim

abbrev changeTimes (a : Crown V) (s t : ℚ) : Crown V := { a with s := s, lead := t }

variable {a : Crown V}
omit [Fintype V] in
theorem Hold.replace (ha : Hold S p k U a) (s t : ℚ) :
    Hold S p k U (changeTimes a s t) := ⟨ha.head,ha.active,ha.maximal⟩

omit [Fintype V] in
theorem Hold.b_le (_ha : Hold S p k U a) : a.b p U ≤ peak p U :=
  peak_le (peak_nn _ _) fun _ hx => le_peak p (mem_erase.mp hx).2

variable [Fintype D]
theorem hold_owner (hf : g.completes P F) (ha : Stable g ρ P)
    (hp : ∀ x,0 ≤ p x) (hs : ∀ x, x ∈ elected g ρ P ↔ 0 < p x)
    (hu : U ∈ g.parts (P ∪ F)) : ∃ a : Crown V, Hold (elected g ρ P) p (rank g ρ) U a := by
  apply hold hp hs (g.nonempty_part hu)
  intro x hx he
  obtain ⟨z,hz,hn,hw,hm⟩ := second_seat hf ha he
  have hv := (g.eq_of_in_part hu _).mp hx
  refine ⟨z,mem_erase.mpr ⟨hn,?_⟩,hz,hm⟩
  rw [hv]
  exact g.in_block.mpr (g.walk_symm hw)

end
end R65.Public
