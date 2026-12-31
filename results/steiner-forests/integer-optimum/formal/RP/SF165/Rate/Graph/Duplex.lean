import RP.SF165.Rate.Graph.Buy

namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical

variable {V X E D I : Type} [DecidableEq X] [DecidableEq D] [Fintype D] [DecidableEq E]
  {F A P : Finset E} {s : E → Mask D} {R : Finset D} {r : E}
  {G : Ends X ↥A} {h : ↥A} {g : Net V E D}
  {W : Submodule Bit (Mask D)} {B : Finset (Mask D)}

structure Duplex (g : Net V E D) (P F : Finset E) (s : E → Mask D) (R : Finset D)
    (A : Finset E) (h : ↥A) (W : Submodule Bit (Mask D)) (B : Finset (Mask D))
    (spared : Finset ↥A) (q : Bool → Bid E D) : Prop where
  pay : ∀ b, Delivered g P F s R B (q b)
  cases : ∀ e ∈ F,∀ i,clip R (s e) = labels R s A i →
    (labels R s A i ∈ W → ∀ b,e ∈ (q b).buy) ∧
    (Free (labels R s A) h W i → (e ∈ (q false).buy ↔ e ∉ (q true).buy)) ∧
    (FreeBridge (labels R s A) h W i → ∀ b,e ∉ (q b).buy) ∧
    (i ∈ spared → ∀ b,e ∉ (q b).buy)

theorem View.duplex (a : View F s R r A G h) (hr : g.Routing P F s)
    (hq : faithful (clip R) (rows id B)) (hw : Protected (labels R s A) h W)
    (hb : W ≤ baseSpace R B) {T : Finset ↥A}
    (safe : ∀ l,Aligned (labels R s A) h l → ∃ J,
      reserved (labels R s A) h W l ≤ J ∧ rows (labels R s A) T ≤ J ∧
      faithful J.mkQ (baseSpace R B)) :
    ∃ q, Duplex g P F s R A h W B T q := by
  obtain ⟨l,hl,sw⟩ := a.code.two_readers h
  have he (b : Bool) : ∃ q,Delivered g P F s R B q ∧ Pattern F s R A h W T (l b) q := by
    obtain ⟨J,h₁,h₂,h₃⟩ := safe _ (hl b)
    exact dispatch a hr hq hw hb (hl b) h₁ h₂ h₃
  choose q hq' using he
  refine ⟨q,fun b => (hq' b).1,?_⟩
  intro e hi i hm
  have hx (b : Bool) := (hq' b).2 e hi i hm
  refine ⟨fun h b => (hx b).1 h,?_,fun h b => (hx b).2.2.1 h,fun h b => (hx b).2.2.2 h⟩
  intro hu
  have hs := sw i hu.1
  rw [(hx false).2.1 hu,(hx true).2.1 hu]
  generalize l false (labels R s A i)=x at *
  generalize l true (labels R s A i)=y at *
  rcases bit_cases x with rfl|rfl <;> rcases bit_cases y with rfl|rfl <;>
    simp [bits_add] at *

def combined (B : Finset (Mask D)) (S : Finset I) (u : I → Mask D) := B ∪ S.image u

theorem base_combined (R : Finset D) (B : Finset (Mask D)) (S : Finset I) (u : I → Mask D) :
    baseSpace R (combined B S u) = baseSpace R B ⊔ rows (clip R ∘ u) S := by
  unfold combined baseSpace
  rw [rows_union]
  simp only [rows,coe_image,Set.image_image,Function.comp_def]

theorem View.extend (a : View F s R r A G h) (hr : g.Routing P F s)
    (hb : Base (labels R s A) R h B) {D₀ S : Finset I} {u : I → Mask D}
    (hq : faithful (clip R) (rows id (combined B D₀ u))) (hs : S ⊆ D₀)
    {T : Finset ↥A} (ht : Indep (whole (labels R s A) h) (labels R s A) T)
    (hm : rows (clip R ∘ u) S ≤ rows (labels R s A) T ⊔ baseSpace R B) :
    ∃ q,Duplex g P F s R A h (baseSpace R B) (combined B S u) ∅ q := by
  have hc : combined B S u ⊆ combined B D₀ u :=
    union_subset_union (Subset.refl _) (image_mono _ hs)
  refine a.duplex hr (hq.sub (rows_mono id hc)) hb.protected
    (by rw [base_combined];exact le_sup_left) ?_
  intro l hl
  refine ⟨reserved (labels R s A) h (baseSpace R B) l,le_rfl,by simp only [rows_empty,bot_le],?_⟩
  apply (clear_extended a.code hb.protected hl ht).sub
  rw [base_combined]
  exact sup_le le_sup_right hm

end
end R65.Rate.Graph
