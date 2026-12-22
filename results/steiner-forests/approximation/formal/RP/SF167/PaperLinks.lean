import RP.SF167.Designated
import RP.SF167.Execution

/-! Additional checks on the release's named interfaces, in a separate import.
No instance-specific proof, numeric assumption or witness has been added.
See the cited base declarations for the original proof steps. -/

namespace R67.Guard
open Finset Submodule Module
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E]
  [DecidableEq D] [Fintype D] {g : Net V E D} {P F : Finset E}
  {v : E → Mask D} {r i j : E} {S : Finset (Mask D)}
  (hm : g.Minimal P F) (hr : g.Routing P F v) (ht : r ∈ F)
include hm hr ht
theorem audit_one_tree (hs : targets v F r S) {Q : Finset D}
    (hq : faithful (clip Q) (Space (v r) S)) :
    ∃ (R : Finset D) (b : Bid E D),
       Q ⊆ R ∧ R.card ≤ Q.card+18*S.card ∧ b.claim = insert (v r) S ∧
       b.masks.card ≤ dim (Space (v r) S) ∧
       (∀ z ∈ b.masks, ∀ d, d ∉ R ∨ g.target P F d ≠ g.owner P F r → z d = 0) ∧
       Bid.certified g P b ∧ b.buy ⊆ pool R F v ∧
       (∀ e ∈ b.buy, g.owner P F e = g.owner P F r) ∧
       ∀ i ∈ F, ∀ j ∈ F, v i+v j=v r →
         (i ∈ b.buy ∨ j ∈ b.buy) ∧
         (i ∈ b.buy → j ∈ b.buy → matchLabel (v r) S (v i)) := by
  obtain ⟨R,hsub,hc,G,_,hf,ha⟩ := shadow hm hr ht hs hq
  let L := (rows (clip R ∘ v) G).mkQ.comp (clip R)
  let R₀ := g.isolate P F (g.owner P F r)
  have he : faithful (L.comp R₀) (Space (v r) S) := by
    intro x hx hu
    have ht' : R₀ x = x := same_tree hm hr ht hs _ hx
    rw [LinearMap.comp_apply,ht'] at hu
    exact hf _ hx hu
  obtain ⟨f,hf',hz⟩ := finite_image he
  let b := purchase F v f (insert (v r) S)
  have hq' : faithful f (rows id (insert (v r) S)) := by rw [rows_insert];exact hf'
  have actual (e) (h : e ∈ b.buy) : e ∈ pool R F v ∧ g.owner P F e = g.owner P F r := by
    have hh : e ∈ F ∧ f (v e) ≠ 0 := mem_filter.mp h
    have hu : R₀ (v e) ≠ 0 := by
      intro hn
      exact hh.2 (hz _ (by rw [LinearMap.comp_apply,hn,map_zero]))
    have het := g.isolate_row hm hr hh.1 (g.owner P F r)
    change R₀ (v e) = _ at het
    split at het
    next h' =>
      refine ⟨in_pool.mpr ⟨hh.1,?_⟩,h'⟩
      intro hh'
      exact hh.2 (hz _ (by rw [LinearMap.comp_apply,het]; unfold L;rw [LinearMap.comp_apply,hh',map_zero]))
    exact (hu het).elim
  have hzero (z : Mask D) (hm' : z ∈ b.masks) (d : D)
      (hd : d ∉ R ∨ g.target P F d ≠ g.owner P F r) : z d=0 := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hm'
    have hx : clip R (R₀ (single d)) = 0 := by
      funext t
      by_cases he : t=d
      · subst t
        rcases hd with hn|hn <;> simp [R₀,clip,single,Net.isolate,hn]
      · simp [R₀,clip,single,Net.isolate,he]
    exact congrFun (hz _ (by unfold L;rw [LinearMap.comp_apply,LinearMap.comp_apply,hx,map_zero])) k
  refine ⟨R,b,hsub,hc,rfl,(width_bound ..).trans_eq (Fintype.card_fin _),hzero,certifies hr hq',fun _ h => (actual _ h).1,fun _ h => (actual _ h).2,?_⟩
  intro i hi j hj hj'
  have hl : f (v i)+f (v j) ≠ 0 := by
    rw [←map_add,hj']
    exact fun h => g.min_used hm hr ht (hf' _ ((show one (v r) ≤ Space (v r) S from
      le_sup_left) (one_mem _)) h)
  constructor
  · by_cases h : f (v i)=0
    · exact .inr (mem_filter.mpr ⟨hj,fun hx => hl (by rw [h,hx,zero_add])⟩)
    exact .inl (mem_filter.mpr ⟨hi,h⟩)
  intro h₁ h₂
  have hh (e) (hh : e ∈ b.buy) : L (v e) ≠ 0 := by
    intro hm'
    have hx := actual _ hh
    apply (mem_filter.mp hh).2
    apply hz
    rw [LinearMap.comp_apply]
    change L (g.isolate P F (g.owner P F r) (v e)) = 0
    rw [g.isolate_row hm hr (in_pool.mp hx.1).1,ite_eq_left hx.2]
    exact hm'
  exact ((ha _ hi _ hj hj').resolve_left (hh i h₁)).resolve_left (hh j h₂)

end
end R67.Guard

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
theorem audit_thin_support (a : Scene g P F h Y T) (hp : LastSeat g P F T J)
    (he : e ∈ F) (he' : a.paths e = finalMask g P F T J)
    (hs : S ⊆ lastPool g P F T J) (ht : targets a.paths F e S) :
    ∃ (R : Finset D) (b : Bid E D),
      a.pivot J ⊆ R ∧ R.card ≤ 25*a.cap J ∧ (∀ d ∈ R,g.target P F d=J) ∧
      b.masks.card ≤ 3 ∧ (∀ z ∈ b.masks, ∀ d ∉ R,z d=0) ∧
      b.claim = insert (finalMask g P F T J) S ∧ Bid.certified g P b ∧
      b.buy ⊆ support F a.paths R ∧
      (∀ i ∈ F,∀ j ∈ F,a.paths i+a.paths j=finalMask g P F T J →
       (i ∈ b.buy ∨ j ∈ b.buy) ∧ (i ∈ b.buy → j ∈ b.buy → matchLabel (finalMask g P F T J) S (a.paths i))) ∧
      dim (rows id b.claim) ≤ 3 ∧ b.claim ⊆ g.labels P h := by
  have hw : insert (a.paths e) S ⊆ lastPool g P F T J :=
    insert_subset (he'.symm ▸ pool_last hp) hs
  have hv := a.pool_faithful hw
  rw [rows_insert] at hv
  obtain ⟨R,b,hR,hb,hc,hnames,hzero,hf,hsub,ho,h₀⟩ := audit_one_tree a.minimal a.routing he ht hv
  have hh := small_rank a.clock hp
  let A := R.filter fun d => g.target P F d=J
  have howner : g.owner P F e = J := by
    obtain ⟨d,hd⟩ := last_named hp
    exact (g.owned a.minimal a.routing he (he'.symm ▸ hd)).symm.trans (last_iff.mp hd).1
  refine ⟨A,b,fun d hd => mem_filter.mpr ⟨hR hd,(a.basis J).owns _ hd⟩,
    ?_,fun _ hd => (mem_filter.mp hd).2,?_,?_,by rw [hc,he'],hf,?_,?_,?_,?_⟩
  · have h₁ := filter_subset (fun d => g.target P F d=J) R
    have h₂ := (card_le_card h₁).trans hb
    have h₃ : S.card ≤ 8 := (card_le_card hs).trans hh.2
    have h₄ : 10 ≤ a.cap J := big.trans (a.low _)
    have h₅ := (a.basis J).length
    unfold A; omega
  · have hdim := (dim_mono (rows_mono id hw)).trans hh.1
    rw [rows_insert] at hdim
    exact hnames.trans hdim
  · intro z hz d hd
    apply hzero z hz d
    by_cases hd' : d ∈ R
    · exact .inr fun hx => hd (mem_filter.mpr ⟨hd',hx.trans howner⟩)
    exact .inl hd'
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
    exact h₀
  · rw [hc]
    exact (dim_mono (rows_mono id hw)).trans hh.1
  · rw [hc]
    exact fun _ hi => (a.pool_basic (hw hi)).1
end Season.Scene
end
end R67.Era

namespace R67.Market
open Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype D] {g : Net V E D}
    {M : Market E D} {T Y : ℚ} {y w : Mask D → ℚ}
variable {P : Finset E}
theorem audit_slot (hc : ∀ i, 0 ≤ w i ∧ w i ≤ refundCap * y i)
    (h : M.Local g P y Y) (t : Slot) {u' : ℚ}
    (hr : u' + (∑ j ∈ (M.billable g y t).claim, w j) ≤ T) :
    g.bill ((M.batches g y).purchase t) + r*u' - r*T ≤
        Pack.estimateTerms M.bid (M.prices g) (fun j => refundCap * y j) w (Pack.chosen (M.packed g y) t) := by
  let A := Pack.chosen (M.packed g y) t
  have hv : ∑ i ∈ A, Bid.debitTo M.bid w i ≤
      (∑ j ∈ (M.billable g y t).claim, w j) +
      ∑ i ∈ A, ∑ j ∈ A, Bid.collision M.bid (fun j => refundCap * y j) i j := by
    unfold billable
    rw [Bid.safe_total _ A (fun i _ => h.cert i) (fun i _ => h.names i),← sum_add_distrib]
    exact sum_le_sum fun i _ => Bid.cancellation _ _ hc i
  have hu : g.bill ((M.batches g y).purchase t) ≤ ∑ i ∈ A, M.prices g i :=
    Bid.pool_bound M.bid A g
  unfold Pack.estimateTerms
  rw [sum_sub_distrib,←mul_sum]
  unfold A at *
  linarith only [hu,mul_le_mul_of_nonneg_left hv r_pos.le,mul_le_mul_of_nonneg_left hr r_pos.le]

variable [Fintype V] [DecidableEq V] {hist : History E}
theorem audit_round (hh : g.Progress P g.cost hist)
    (h : M.Local g P (g.publicTime P hist) (g.volume hist P))
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ refundCap * g.publicTime P hist i)
    (t : Slot → ℚ)
    (hr : ∀ i, t i + (∑ j ∈ (M.billable g (g.publicTime P hist) i).claim, w j) ≤ T) :
    p*(∑ i : Slot, unit *
       (g.bill ((M.batches g (g.publicTime P hist)).purchase i)+r*t i-r*T)) ≤
      p*M.C g - J*M.earned w + J*refundCap*(massCap*M.C g/B₀+
       eta*(1+massCap)/2*g.volume hist P) := by
  let y := g.publicTime P hist
  have hc1 := Bid.all_scaled M.bid (g.ledger_funded hh) M.nn h.total h.cert
  have h0 := Pack.universal M.bid M.mass (M.prices g) (fun j => refundCap * y j)
    (fun i => ⟨M.nn i,h.one i⟩) h.total
    (fun j => mul_nonneg ref_pos.le (g.public_nn _ _ j)) hc1 w hw
  have hs := mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
      (audit_slot hw h i (hr i)) unit_pos.le)) p_pos.le
  have he := hs.trans h0
  have hsum : (∑ σ, refundCap * y σ) = refundCap * g.volume hist P := by
    rw [← mul_sum, show (∑ σ, y σ) = _ from g.sum_public hh]
  rw [hsum] at he
  unfold C earned v
  exact he.trans_eq (by ring)
end
end R67.Market

#print axioms R67.Guard.audit_one_tree
#print axioms R67.Era.Season.Scene.audit_thin_support
#print axioms R67.Market.audit_slot
#print axioms R67.Market.audit_round
