import RP.SF85.TraceLine
namespace R85.Parcel
noncomputable section
open Finset
open scoped Classical
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band


/-- Jump from a common genuine endpoint to the exit of its right-hand cell.
All its direct requests disappear together. -/
theorem ChainBid.landing (r : ChainBid g a dev q b y z T d)
    (hq : Ruler g q) (hx : Link g x (g.ask (a i center)).1 b) (hi : i ∈ T) :
    ∃ K ⊆ T,BidsAt g a dev q b x z K (2*b+d) := by
  induction r with
  | direct => exact (notMem_empty _ hi).elim
  | @cons v w e z S U c t h hu _ l ih =>
    have hp := add_nonneg (hq.nn v w) hu.cost
    by_cases hs : i ∈ S
    · have hv := hx.compose (hu.near.2 i hs)
      exact ⟨U,subset_union_right,(l.start hq hv.reachable).more
        (by linarith only [hp,hq.buy hv])⟩
    obtain ⟨K,hK,hr⟩ := ih ((mem_union.mp hi).resolve_left hs)
    exact ⟨K,hK.trans subset_union_right,hr.more (by linarith only [hp])⟩

/-- Crossing names can be cleared for a cost independent of their number.
Even when endpoints are not adjacent, a real shared left terminal suffices. -/
theorem ChainBid.splice (l : ChainBid g a dev q b x y A c)
    (r : ChainBid g a dev q b w z T d) (hq : Ruler g q)
    (hd : ¬Disjoint A T) :
    ∃ K ⊆ A ∪ T,BidsAt g a dev q b x z K (c+d+2*b) := by
  induction l with
  | direct => exact (hd (disjoint_empty_left _)).elim
  | @cons x y v w' S U c' t h hu hsep tail ih =>
    by_cases hs : Disjoint S T
    · obtain ⟨K,hK,a',he,hr⟩ := ih (fun h => hd (disjoint_union_left.mpr ⟨hs,h⟩))
      have hse := (disjoint_union_right.mpr ⟨hsep,hs⟩).mono_right hK
      exact ⟨S ∪ K,by rw [union_assoc];exact union_subset_union (Subset.refl _) hK,
        (ChainBid.cons h hu hse hr).up (by linarith only [he])⟩
    obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hs
    obtain ⟨K,hK,c₀,h₀,hv⟩ := r.landing hq (hu.near.1 i hi) hj
    exact ⟨K,hK.trans subset_union_right,
      (hv.start hq h).more (by linarith only [h₀,hu.cost,tail.nonnegative hq])⟩

theorem ChainBid.merge (l : ChainBid g a dev q b x y A c)
    (r : ChainBid g a dev q b y z T d) (hq : Ruler g q) (hb : 0 ≤ b) :
    ∃ K,BidsAt g a dev q b x z K (c+d+2*b) := by
  by_cases hd : Disjoint A T
  · exact ⟨_,(l.glue r hq hd).more (le_add_of_nonneg_right (by positivity))⟩
  obtain ⟨K,_,h⟩ := l.splice r hq hd
  exact ⟨K,h⟩

end
end R85.Parcel

