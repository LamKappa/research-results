import RP.SF165.Ledger.Incoming

namespace R65.Ledger
noncomputable section
open R67 R67.Era R67.Era.Season Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {U W J C : Finset V} {i j : Mask D} {d : D}
    {n b : ℕ} [prec : Era.Season.Precision]

variable [DecidableEq D] {c : Season.Scene g P F h Y T} {L : Supply.ListOf D}
    {s₀ w : Mask D → ℚ} {A : Rate.Atlas}

namespace Role

theorem packet_bound (c : Season.Scene g P F h Y T) (ho : Offered g P h L n) (J : Finset V) :
    (∑ i ∈ packetHit c L J,g.publicTime P h i) ≤
      4*n*Supply.Grades.arity n * charge g P F T J (c.cap J) := by
  have hx (q) (hq : q ∈ T) (U) (hu : U ∈ g.active q.old) (hi : word g U ∈ packetHit c L J) :
      q.finish ≤ c.previous J :=
    Season.Scene.Brief.earlier c hq (c.early_at hq hu (mem_filter.mp hi).2.1)
  have ht (i) (hi : i ∈ packetHit c L J) := (mem_filter.mp hi).2.2
  apply (funded_prefix c.clock (c.previous_nn J) (filter_subset ..) ht hx).trans
  rw [← c.previous_sum,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (c.previous_nn _)
  have he : ((mentioned c L J).card:ℚ) ≤ ↑(c.cap J*(2*n)*Supply.Grades.arity n) :=
    Nat.cast_le.mpr (mentioned_card c ho J)
  push_cast at he
  linarith only [he]

theorem small_bound (c : Season.Scene g P F h Y T) (ho : Offered g P h L n) (J : Finset V) :
    (∑ i ∈ subsetHit c L J,g.publicTime P h i) ≤
      4*n*maxSubs * charge g P F T J (c.cap J) := by
  have he : ((subsetHit c L J).card:ℚ) ≤ ↑(c.cap J*(2*n)*maxSubs) :=
    Nat.cast_le.mpr (sub_card c ho J)
  have hx (i) (hi : i ∈ subsetHit c L J) := early_time (mem_filter.mp hi).2
  apply (sum_le_sum hx).trans
  rw [sum_const,nsmul_eq_mul,←c.previous_sum,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (c.previous_nn _)
  push_cast at he
  linarith only [he]

def chargeFactor (n : ℕ) : ℚ :=
  4/Cfg.δ + (4*n*Supply.Grades.arity n + 4*n*maxSubs)
def losses (c : Season.Scene g P F h Y T) (L : Supply.ListOf D) :=
  (g.labels P h).filter fun i => extra c L i

omit prec in
theorem union_le {X : Type} [DecidableEq X] {A B : Finset X}
    (w : X → ℚ) (hw : ∀ i,0 ≤ w i) :
    (∑ i ∈ A ∪ B,w i) ≤ (∑ i ∈ A,w i) + ∑ i ∈ B,w i :=
  le_trans (le_add_of_nonneg_right (sum_nonneg (f:=w) (s:=A ∩ B)
    (fun _ _ => hw _))) sum_union_inter.le

theorem total_errors (c : Season.Scene g P F h Y T) (ho : Offered g P h L n) :
    (∑ i ∈ losses c L,g.publicTime P h i) ≤ chargeFactor n * Season.tiny * g.bill F := by
  let Z J := badKnown c J ∪ earlyHits c L J
  have hsub : losses c L ⊆ univ.biUnion Z := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨J,hJ⟩ := extra_cases hi he
    exact mem_biUnion.mpr ⟨J,mem_univ _,hJ⟩
  have hu : (∑ i ∈ losses c L,g.publicTime P h i) ≤
      ∑ J,∑ i ∈ Z J,g.publicTime P h i :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => g.public_nn ..)).trans
      (Season.Scene.bi_cost _ (g.public_nn _ _) _ _)
  have h₀ : 0 ≤ chargeFactor n := by unfold chargeFactor Cfg.δ;positivity
  rw [mul_assoc]
  refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left c.small h₀))
  unfold endBill
  rw [mul_sum]
  apply sum_le_sum
  intro J _
  unfold chargeFactor
  rw [add_mul,add_mul]
  apply (union_le _ (g.public_nn _ _)).trans
  refine add_le_add (missed _ _) ?_
  apply (sum_le_sum_of_subset_of_nonneg (cover ho.law _) (fun _ _ _ => g.public_nn ..)).trans
  exact (union_le _ (g.public_nn _ _)).trans (add_le_add (packet_bound c ho _) (small_bound c ho _))

end Role
end
end R65.Ledger
