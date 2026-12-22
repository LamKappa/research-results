import RP.SF167.Sizing
import RP.SF167.OwnerShadow
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

theorem four_names (g : Net V E D) (P F : Finset E) (r : Era V E)
    (J : Finset V) (h₄ : count g P F r J ≤ 4) :
    ∃ D₀ : Finset D, (∀ d ∈ D₀, g.target P F d = J ∧ waits g r d) ∧
      D₀.card ≤ 3 ∧
      ∀ σ ∈ projected g P F r J, (∀ d ∈ D₀, σ d = 0) →
        ∀ d, g.target P F d=J → σ d=0 := by
  let N := (univ : Finset D).filter (fun d => g.target P F d=J ∧ waits g r d)
  let B := traffic g P F r J
  let z := oldNames g r
  have hn₀ (d : D) (hd : d ∈ N) : (z.ends d).1 ∈ B ∧ (z.ends d).2 ∈ B := by
    obtain ⟨_,he,hw⟩ := mem_filter.mp hd
    exact ⟨owner_row.mpr ⟨d,he,hw,mem_insert_self _ _⟩,
      owner_row.mpr ⟨d,he,hw,mem_insert_of_mem (mem_singleton_self _)⟩⟩
  obtain ⟨D₀,hs,hcover,hcard⟩ := z.supplement ∅ hn₀
  refine ⟨D₀,fun _ hd => (mem_filter.mp (hs hd)).2,?_,?_⟩
  · have hc : D₀.card + z.spread (∅ ∪ D₀) B ≤ 4 :=
      (hcard B (Subset.refl _)).trans (card_image_le.trans h₄)
    by_cases hn : B.Nonempty
    · have hh : 0 < z.spread (∅ ∪ D₀) B := card_pos.mpr (hn.image _)
      omega
    have he : N=∅ := eq_empty_of_forall_notMem (fun i hi => hn ⟨_,(hn₀ i hi).1⟩)
    rw [he] at hs
    rw [subset_empty.mp hs,card_empty]
    decide
  · intro σ hσ h0 d he
    obtain ⟨c,hc,hv⟩ := hσ
    rw [hv d he]
    apply sub_eq_zero.mpr
    by_cases hw : g.walk r.old (g.ask d).1 (g.ask d).2
    · exact g.walk_const hw hc
    obtain ⟨l,hl⟩ := lift_potential hc
    have hcl : z.closed D₀ l := by
      intro i hi
      have h1 := (mem_filter.mp (hs hi)).2.1
      have h2 := (hv i h1).symm.trans (h0 _ hi)
      change l (g.block r.old (g.ask i).1) = l (g.block r.old (g.ask i).2)
      rw [hl,hl]
      exact sub_eq_zero.mp h2
    have hreach := hcover d (mem_filter.mpr ⟨mem_univ _,he,hw⟩)
    rw [empty_union] at hreach
    rw [← hl,← hl (g.ask d).2]
    exact z.walk_const hreach hcl


namespace Season
open Parcel
def lastPool (g : Net V E D) (P F : Finset E) (T : Finset (Era V E)) (J : Finset V) :=
  univ.filter fun i => owners g P F i={J} ∧ timely g P F T (fun _ => 4) J i

theorem pool_mem : i ∈ lastPool g P F T J ↔ owners g P F i={J} ∧
    timely g P F T (fun _ => 4) J i := by simp only [lastPool,mem_filter,mem_univ,true_and]

theorem off_tree {S : Finset (Mask D)} (hx : ∀ i ∈ S,owners g P F i={J})
    (hi : σ ∈ rows id S) (hd : g.target P F d ≠ J) : σ d=0 := by
  have hf : rows id S ≤ freePart g P F (g.target P F d) := by
    apply rows_le.mpr
    intro i hi e he
    by_contra hn
    exact hd (he.symm.trans (private_name (hx i hi) hn))
  exact hf hi d rfl

theorem small_basis (hc : ActualClock g P F h Y T) (J : Finset V)
    (hp : LastSeat g P F T J) :
    ∃ R : Finset D, R.card ≤ 3 ∧ Port.Resolves R (lastPool g P F T J) := by
  let m : Finset V → ℕ := fun _ => 4
  have hn : (allowed g P F T J m).Nonempty := by
    obtain ⟨r,hr,_,_,_,h₂,_⟩ := hp
    exact ⟨r,mem_filter.mpr ⟨hr,by rw [h₂];decide,by rw [h₂];decide⟩⟩
  obtain ⟨r,hr,hmin⟩ := exists_min_image _ finish hn
  obtain ⟨hr,_,h₄⟩ := mem_filter.mp hr
  obtain ⟨R,_,hR,hv⟩ := four_names g P F r J h₄
  have ht : rows id (lastPool g P F T J) ≤ projected g P F r J := by
    apply rows_le.mpr
    intro i hi
    obtain ⟨ho,q,hq,U,hu,rfl,h₂⟩ := pool_mem.mp hi
    have hj : J ∈ owners g P F (word g U) := ho.symm ▸ mem_singleton_self _
    have h' : q ∈ allowed g P F T J m := mem_filter.mpr ⟨hq,active_at hj hu,h₂⟩
    exact project_word (hc.nested hr hq (hmin q h')).1 hu P F J
  refine ⟨R,hR,?_⟩
  intro i hi hz
  funext d
  by_cases hd : g.target P F d=J
  · exact hv i (ht hi) hz d hd
  exact off_tree (fun _ h => (pool_mem.mp h).1) hi hd

theorem small_rank (hc : ActualClock g P F h Y T) (hp : LastSeat g P F T J) :
    dim (rows id (lastPool g P F T J)) ≤ 3 ∧ (lastPool g P F T J).card ≤ 8 := by
  obtain ⟨S,_,h₁,h₂⟩ := row_basis id (lastPool g P F T J)
  obtain ⟨R,hR,hv⟩ := small_basis hc J hp
  have h₃ := (coord_size hv).trans hR
  exact ⟨h₃,(card_le_card (show lastPool g P F T J ⊆ alphabet S from fun i hi =>
    in_alphabet.mpr (h₂ ▸ row_mem id hi))).trans (word_cap (h₁.le.trans h₃))⟩

end Season
end
end R67.Era
