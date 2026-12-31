import RP.SF165.Rate.Graph.Single
import RP.SF165.Supply.Measurement
import RP.SF165.Rate.Graph.Freedom
import RP.SF165.Rate.Graph.Union

/-! Actual bids use original demand coordinates. All statements about
purchases and unused edges are quantified over every real occurrence of a
projected label, not only over the chosen representative. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {V X E D : Type} [DecidableEq X] [DecidableEq D] [Fintype D] [DecidableEq E]
  {F A P : Finset E} {s : E → Mask D} {R : Finset D} {r : E}
  {G : Ends X ↥A} {h : ↥A} {g : Net V E D}
  {W J : Submodule Bit (Mask D)} {B : Finset (Mask D)}

omit [Fintype D] in
theorem Base.protected {v : ↥A → Mask D} (b : Base v R h B) :
    Protected v h (baseSpace R B) := by
  refine ⟨b.root,rows_le.mpr ?_⟩
  intro z hz
  obtain ⟨i,hi,he⟩ := b.named _ hz
  rw [← he]
  exact row_mem v (mem_filter.mpr ⟨hi,he.symm ▸ row_mem (clip R) hz⟩)

structure Delivered (g : Net V E D) (P F : Finset E) (s : E → Mask D)
    (R : Finset D) (B : Finset (Mask D)) (b : Bid E D) : Prop where
  claim : b.claim=B
  certified : Bid.certified g P b
  width : b.masks.card ≤ dim (rows id B)
  restricted : ∀ z ∈ b.masks,∀ d ∉ R,z d=0
  support : b.buy ⊆ pool R F s
  measurement : ∃ (n : ℕ) (f : Mask D →ₗ[Bit] Mask (Fin n)),
    Supply.Pins.Measurement.uses R f ∧ faithful f (rows id B) ∧
    b.buy = Supply.Pins.Measurement.core F s f

def Pattern (F : Finset E) (s : E → Mask D) (R : Finset D) (A : Finset E) (h : ↥A)
    (W : Submodule Bit (Mask D)) (spared : Finset ↥A)
    (l : Mask D →ₗ[Bit] Bit) (b : Bid E D) : Prop :=
  let v := labels R s A
  ∀ e ∈ F,∀ i,clip R (s e)=v i →
    (v i ∈ W → e ∈ b.buy) ∧
    (Free v h W i → (e ∈ b.buy ↔ l (v i)=1)) ∧
    (FreeBridge v h W i → e ∉ b.buy) ∧
    (i ∈ spared → e ∉ b.buy)

omit [Fintype D] in
theorem clip_single {d : D} (hd : d ∉ R) : clip R (single d)=0 := by
  funext u
  by_cases h : u=d
  · subst u; simp [clip,hd]
  simp [clip,single,h]

omit [DecidableEq E] in
theorem purchase_supported {ι : Type} [Fintype ι] (F : Finset E) (s : E → Mask D)
    (R : Finset D) (f : Mask D →ₗ[Bit] Mask ι) (B : Finset (Mask D)) :
    let b := purchase F s (f.comp (clip R)) B
    (∀ z ∈ b.masks,∀ d ∉ R,z d=0) ∧ b.buy ⊆ pool R F s := by
  constructor
  · intro z hz d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact congrFun (show f (clip R (Guard.single d))=0 by rw [clip_single hd,map_zero]) i
  intro e he
  obtain ⟨hE,he'⟩ := mem_filter.mp he
  exact in_pool.mpr ⟨hE,fun h₀ => he' (by rw [LinearMap.comp_apply,h₀,map_zero])⟩

omit [Fintype D] in
theorem transfer_faithful {ι : Type} {f : Mask D →ₗ[Bit] Mask ι}
    (hf : faithful f (baseSpace R B)) (hq : faithful (clip R) (rows id B)) :
    faithful (f.comp (clip R)) (rows id B) := by
  intro x hx he
  have hm : clip R x ∈ baseSpace R B := by
    rw [←baseSpace_map]
    exact ⟨x,hx,rfl⟩
  exact hq _ hx (hf _ hm he)

theorem dispatch (a : View F s R r A G h) (hr : g.Routing P F s)
    (hq : faithful (clip R) (rows id B)) (hw : Protected (labels R s A) h W)
    (hb : W ≤ baseSpace R B) {l : Mask D →ₗ[Bit] Bit} (hl : Aligned (labels R s A) h l)
    {T : Finset ↥A} (hz : reserved (labels R s A) h W l ≤ J)
    (hs : rows (labels R s A) T ≤ J)
    (hf : faithful J.mkQ (baseSpace R B)) :
    ∃ b,Delivered g P F s R B b ∧ Pattern F s R A h W T l b := by
  let v := labels R s A
  obtain ⟨f,hf',hm⟩ := finite_image hf
  have h₁ := purchase_supported F s R f B
  let b := purchase F s (f.comp (clip R)) B
  have h₂ : b.masks.card ≤ dim (rows id B) := by
    have dimB : dim (baseSpace R B) = dim (rows id B) := by
      rw [← baseSpace_map]
      exact dim_transport hq
    exact (width_bound F s (f.comp (clip R)) B).trans_eq ((Fintype.card_fin _).trans dimB)
  have h₃ : ∀ x ∈ J,f x=0 := fun x hx => hm x (by
    rw [mkQ_apply,Submodule.Quotient.mk_eq_zero];exact hx)
  have h₄ (i) (hi : v i ∈ W) : f (v i) ≠ 0 := fun h₀ =>
    a.code.nonzero i (hf' _ (hb hi) h₀)
  refine ⟨b,⟨rfl,certifies hr (transfer_faithful hf' hq),h₂,h₁.1,h₁.2,
    ⟨_,f.comp (clip R),Supply.Pins.Measurement.clipped R f,transfer_faithful hf' hq,by
      ext i
      simp only [b,purchase,Supply.Pins.Measurement.core,mem_filter]⟩⟩,?_⟩
  intro e he i hi
  have iff : e ∈ b.buy ↔ f (v i) ≠ 0 := by
    change e ∈ F.filter (fun e => f (clip R (s e)) ≠ 0) ↔ _
    rw [mem_filter,hi]
    exact and_iff_right he
  refine ⟨fun ht => iff.mpr (h₄ i ht),?_,?_,?_⟩
  · intro h₀
    exact iff.trans (free_nonzero hw.root hl h₀ (h₄ h hw.root) (fun _ ht => h₃ _ (hz ht)))
  · exact fun h₀ hn => iff.mp hn (h₃ _ (hz (bridge_dark hw.root hl h₀)))
  exact fun ht hn => iff.mp hn (h₃ _ (hs (row_mem _ ht)))

end
end R65.Rate.Graph
