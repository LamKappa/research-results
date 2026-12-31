import RP.SF167.FourSeats
namespace R67.Era
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {s : E → Mask D}
    {h : History E} {Y : ℚ} {T : Finset (Era V E)}
    {q r z : Era V E} {C J U J' W : Finset V}
    {i j σ : Mask D} {d : D}

namespace Season.Scene
open Parcel Docket Sweep
variable [tune : Precision]
    {a : Scene g P F h Y T} {cfg : Setup} {Q : Partition V} {X : Finset (Mask D)}

open R67.Guard
variable [DecidableEq D] {S : Finset (Mask D)} {e : E}

omit [DecidableEq D] in
theorem pool_basic (a : Scene g P F h Y T) (hi : i ∈ lastPool g P F T J) :
    i ∈ g.labels P h ∧ a.basic i := by
  obtain ⟨ho,r,hr,U,hu,rfl,h₄⟩ := pool_mem.mp hi
  refine ⟨appears_public a.clock hr hu,?_,by rw [ho,card_singleton]⟩
  intro K hk
  refine ⟨r,hr,U,hu,rfl,?_⟩
  rw [mem_singleton.mp (ho ▸ hk : K ∈ ({J} : Finset (Finset V)))]
  exact h₄.trans (((by decide : 4≤10).trans big).trans (a.low J))

omit tune [DecidableEq D] in
theorem pool_last (hp : LastSeat g P F T J) :
    finalMask g P F T J ∈ lastPool g P F T J := by
  obtain ⟨r,hr,U,hu,ho,hn,hf⟩ := hp
  rw [←hf,pool_mem]
  exact ⟨ho,r,hr,U,hu,rfl,(hn.trans_le (by decide : 2 ≤ 4))⟩

theorem pool_faithful (a : Scene g P F h Y T) (hs : S ⊆ lastPool g P F T J) :
    faithful (clip (a.pivot J)) (rows id S) := by
  intro i hi h₀
  funext d
  by_cases hd : g.target P F d=J
  · have hp : S ⊆ present g P F T a.cap J :=
      fun _ hj => a.maybe_member ((a.pool_basic (hs hj)).2.1 J)
    apply (a.basis J).detects i (rows_mono id hp hi) _ d hd
    intro t ht
    simpa [clip,ht] using congrFun h₀ t
  exact off_tree (fun _ hj => (pool_mem.mp (hs hj)).1) hi hd

theorem thin_support (a : Scene g P F h Y T) (hp : LastSeat g P F T J)
    (he : e ∈ F) (he' : a.paths e = finalMask g P F T J)
    (hs : S ⊆ lastPool g P F T J) (ht : targets a.paths F e S) :
    ∃ (R : Finset D) (b : Bid E D),
      a.pivot J ⊆ R ∧ R.card ≤ 25*a.cap J ∧ (∀ d ∈ R,g.target P F d=J) ∧
      b.claim = insert (finalMask g P F T J) S ∧ Bid.certified g P b ∧
      b.buy ⊆ support F a.paths R ∧
      (∀ i ∈ F,∀ j ∈ F,a.paths i+a.paths j=finalMask g P F T J →
       i ∈ b.buy → j ∈ b.buy → matchLabel (finalMask g P F T J) S (a.paths i)) ∧
      dim (rows id b.claim) ≤ 3 ∧ b.claim ⊆ g.labels P h := by
  have hw : insert (a.paths e) S ⊆ lastPool g P F T J :=
    insert_subset (he'.symm ▸ pool_last hp) hs
  have hv := a.pool_faithful hw
  rw [rows_insert] at hv
  obtain ⟨R,b,hR,hb,hc,hf,hsub,ho,h₀⟩ := one_tree a.minimal a.routing he ht hv
  have hh := small_rank a.clock hp
  let A := R.filter fun d => g.target P F d=J
  have howner : g.owner P F e = J := by
    obtain ⟨d,hd⟩ := last_named hp
    exact (g.owned a.minimal a.routing he (he'.symm ▸ hd)).symm.trans (last_iff.mp hd).1
  refine ⟨A,b,fun d hd => mem_filter.mpr ⟨hR hd,(a.basis J).owns _ hd⟩,
    ?_,fun _ hd => (mem_filter.mp hd).2,by rw [hc,he'],hf,?_,?_,?_,?_⟩
  · have h₁ := filter_subset (fun d => g.target P F d=J) R
    have h₂ := (card_le_card h₁).trans hb
    have h₃ : S.card ≤ 8 := (card_le_card hs).trans hh.2
    have h₄ : 10 ≤ a.cap J := big.trans (a.low _)
    have h₅ := (a.basis J).length
    unfold A; omega
  · intro i hi
    obtain ⟨hi',hv⟩ := in_pool.mp (hsub hi)
    refine mem_filter.mpr ⟨hi',?_⟩
    by_contra! h₁
    apply hv
    funext d
    by_cases hd : d ∈ R
    · have h₂ : a.paths i d=0 := by
        by_contra h₃
        have hx := (g.owned a.minimal a.routing hi' h₃).trans ((ho _ hi).trans howner)
        exact h₃ (h₁ _ (mem_filter.mpr ⟨hd,hx⟩))
      simp [clip,hd,h₂]
    simp [clip,hd]
  · rw [←he']
    exact fun i hi j hj hh' => (h₀ i hi j hj hh').2
  · rw [hc]
    exact (dim_mono (rows_mono id hw)).trans hh.1
  · rw [hc]
    exact fun _ hi => (a.pool_basic (hw hi)).1
end Season.Scene
end
end R67.Era
