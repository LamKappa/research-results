import RP.SF167.SmallHead
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

variable [tune : Precision]
namespace Scene
open Parcel Docket
variable [DecidableEq D] [Fintype E] {a : Scene g P F h Y T}
    {s₀ : Prices D} {cfg : Setup} {τ : ℚ}

omit tune [DecidableEq D] [Fintype E] in
theorem alone_at (hi : owners g P F i={J}) (hd : i d ≠0) : g.target P F d=J :=
  mem_singleton.mp (hi ▸ (owner_iff.mpr ⟨d,hd,rfl⟩ : g.target P F d ∈ owners g P F i))

omit [Fintype D] tune [DecidableEq D] [Fintype E] in
theorem within_owner (g : Net V E D) (P F : Finset E) (J : Finset V)
    (hx : g.block (P ∪ F) x=J) (hy : g.block (P ∪ F) y=J) :
    (prepaid g P).within x y (g.bill (tree g P F J)) := by
  have hw : g.walk (P ∪ tree g P F J) x y := by
    apply g.walk_iff_cut.mpr
    intro l hl
    let l' (z : V) := if g.block (P ∪ F) z=J then l z else 0
    have he : g.closed (P ∪ F) l' := by
      intro i hi
      have h1 := g.block_eq.mpr (g.walk_edge hi)
      unfold l'
      rw [← h1]
      split
      next h =>
        apply hl
        rcases mem_union.mp hi with he|he
        · exact mem_union_left _ he
        exact mem_union_right _ (mem_filter.mpr ⟨he,h⟩)
      rfl
    simpa only [l',ite_eq_left hx,ite_eq_left hy] using
      g.walk_const (g.block_eq.mp (hx.trans hy.symm)) he
  refine ⟨_,hw,?_⟩
  rw [after_price]
  exact g.bill_mono (by
    intro e he
    exact (mem_union.mp (mem_sdiff.mp he).1).resolve_left (mem_sdiff.mp he).2)

variable (a : Scene g P F h Y T)

include a in
omit [DecidableEq D] [Fintype E] in
theorem same_endpoint (hb : owners g P F i={J}) (hd : i d≠0) :
    g.block (P ∪ F) (g.ask d).1=J ∧ g.block (P ∪ F) (g.ask d).2=J :=
  ⟨alone_at hb hd,(g.block_eq.mpr (a.minimal.serves d)).symm.trans (alone_at hb hd)⟩

include a in
omit [Fintype E] in
theorem packet_owner {z : ListOf D} (hl : Law g P h z) (hi : i ∈ z.enabled)
    (ho : owners g P F i={J}) (x y : Net.Arm) :
    (prepaid g P).within (g.endsAt z.packet (i,x)) (g.endsAt z.packet (i,y))
      (g.bill (tree g P F J)) := by
  have he (v : Net.Arm) : g.block (P ∪ F) (g.endsAt z.packet (i,v))=J := by
    obtain ⟨ha,hb⟩ := a.same_endpoint ho (hl.marks i hi v.1)
    unfold Net.endsAt
    dsimp only
    split
    · exact hb
    exact ha
  exact within_owner _ _ _ _ (he x) (he y)

omit [DecidableEq D] [Fintype E] in
theorem log_bound (J : Finset V) :
    Port.Resolves (a.pivot J) (a.pureWords J) := by
  intro σ hs hz
  have ht : σ ∈ rows id (present g P F T a.cap J) := by
    refine rows_mono id ?_ hs
    intro i hi
    exact a.maybe_member fun hj => (mem_filter.mp hi).2.1.1 _ hj
  funext d
  by_cases hd : g.target P F d = J
  · exact (a.basis J).detects σ ht hz d hd
  have hv : rows id (a.pureWords J) ≤ freePart g P F (g.target P F d) := by
    apply rows_le.mpr
    intro i hi d' hd'
    by_contra hn
    exact hd (hd'.symm.trans (alone_at (mem_filter.mp hi).2.2 hn))
  exact hv hs d rfl

omit [DecidableEq D] [Fintype E] in
theorem word_limit (J : Finset V) : (a.pureWords J).card ≤ 2^(threshold rounds) := by
  obtain ⟨S,_,h1,h2⟩ := row_basis id (a.pureWords J)
  have hn : S.card ≤ threshold rounds :=
    h1.le.trans ((coord_size (a.log_bound J)).trans (a.pivot_high J))
  exact (card_le_card (show a.pureWords J ⊆ alphabet S from fun i hi =>
    in_alphabet.mpr (h2 ▸ row_mem id hi))).trans (word_cap hn)

omit [DecidableEq D] [Fintype E] in
theorem forced (hi : i ∈ g.labels P h) (hk : a.basic i) :
    ∃ J,i ∈ a.pureWords J := by
  obtain ⟨J,hJ⟩ := card_eq_one.mp hk.2
  exact ⟨J,mem_filter.mpr ⟨hi,hk,hJ⟩⟩
end Scene
end Season
end Era
end
end R67
