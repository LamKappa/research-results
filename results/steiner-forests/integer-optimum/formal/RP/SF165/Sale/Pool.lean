import RP.SF165.Sale.UniformBound
import RP.SF167.Tender

/-! Actual edge purchases only. Pooled claims use the same physical support
as the recursive calls. Collisions cancel credit, never physical material. -/
namespace R65.Sale
noncomputable section
open R67 Finset
open scoped Classical

variable {V E D I : Type} [Fintype D] [Fintype I] [DecidableEq I] [DecidableEq E]
  {g : Net V E D} {P F : Finset E} (x : I → Bid E D) {w y : Mask D → ℚ}

omit [Fintype I] [DecidableEq E] in
theorem scaled_collision (y : Mask D → ℚ) (i j : I) :
    Bid.collision x (fun σ => refundCap * y σ) i j = refundCap * Bid.collision x y i j := by
  unfold Bid.collision
  split
  · simp
  rw [mul_sum]
  simp only [mul_ite,mul_zero]

omit [DecidableEq E] in
theorem all_scaled {Z : R → Stamp V} {A : Finset R} (book : g.Funded P Z A)
    {a : I → ℚ} (ha : ∀ i, 0 ≤ a i) (hc : ∀ σ, Bid.fraction x a σ ≤ massCap)
    (hx : ∀ i, Bid.certified g P (x i)) :
    (∑ i, ∑ j, a i * a j * Bid.collision x (fun σ => refundCap * g.exposure Z A σ) i j) ≤
       refundCap * massCap * ∑ i, a i * g.bill (x i).buy := by
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Bid.total_overlaps x book ha hc hx) ref_pos.le)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [scaled_collision,mul_left_comm]

variable (m : R67.Market E D)
def prices (m : R67.Market E D) (g : Net V E D) (y : Mask D → ℚ) :=
  Pack.table m.bid m.mass (m.prices g) (fun j => refundCap*y j)
def receipt (m : R67.Market E D) (g : Net V E D) (y : Mask D → ℚ) (t : Slot) :=
  Bid.secure m.bid (Pack.chosen (prices m g y) t)
def combine (m : R67.Market E D) (g : Net V E D) (y : Mask D → ℚ) : Offer E M :=
  ⟨m.stop,fun t => (Bid.pool m.bid (Pack.chosen (prices m g y) t)).buy⟩

structure Local (m : R67.Market E D) (g : Net V E D) (P : Finset E) (y : Mask D → ℚ)
    (Y : ℚ) : Prop where
  cert : ∀ i, Bid.certified g P (m.bid i)
  names : ∀ i,(0:Mask D) ∉ (m.bid i).claim
  one : ∀ i,m.mass i ≤ 1
  total : ∀ σ,m.v σ ≤ massCap
  settled : m.C g ≤ quoteCap*massCap*Y

variable {m} {Y : ℚ}

theorem cert (hc : Local m g P y Y) (t : Slot) : Bid.certified g P (receipt m g y t) :=
  Bid.secured _ _ (fun i _ => hc.cert i)

theorem point [Fintype E] (hc : Local m g P y Y) (t : Slot)
    (hw : ∀ σ,0 ≤ w σ ∧ w σ ≤ refundCap*y σ)
    (hr : Pricing.removal g P F w) :
    g.bill ((combine m g y).take t) + r*g.opt (P ∪ (combine m g y).take t) - r*g.bill F ≤
      Pack.estimateTerms m.bid (m.prices g) (fun j => refundCap*y j) w
        (Pack.chosen (prices m g y) t) := by
  obtain ⟨H,_,he,hb⟩ := hr _ (cert hc t)
  have h₀ : g.opt (P ∪ (combine m g y).take t) + (∑ j ∈ (receipt m g y t).claim,w j) ≤ g.bill F :=
    (add_le_add (g.opt_le he) le_rfl).trans hb
  let A := Pack.chosen (prices m g y) t
  have hv : ∑ i ∈ A, Bid.debitTo m.bid w i ≤
      (∑ j ∈ (receipt m g y t).claim,w j) +
      ∑ i ∈ A,∑ j ∈ A,Bid.collision m.bid (fun j => refundCap*y j) i j := by
    unfold receipt
    rw [Bid.safe_total _ A (fun i _ => hc.cert i) (fun i _ => hc.names i),← sum_add_distrib]
    exact sum_le_sum fun i _ => Bid.cancellation _ _ hw i
  have hu : g.bill ((combine m g y).take t) ≤ ∑ i ∈ A, m.prices g i := Bid.pool_bound _ A g
  unfold Pack.estimateTerms
  rw [sum_sub_distrib,← mul_sum]
  unfold A at *
  linarith only [hu,mul_le_mul_of_nonneg_left hv r_pos.le,mul_le_mul_of_nonneg_left h₀ r_pos.le]

end
end R65.Sale
