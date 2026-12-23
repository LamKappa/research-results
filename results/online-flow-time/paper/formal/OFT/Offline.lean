module

public import OFT.Sample

/-! The explicit feasible comparison is charged in expectation using
only the second moment of a finite independent sum. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]

theorem Law.excess (P : Law α) (f : ι → α → ℝ) {L T : ℝ}
    (hL : 0 ≤ L) (hf : ∀ i a, 0 ≤ f i a ∧ f i a ≤ L)
    (hT : ∑ i, P.E (f i) ≤ T) :
    (P.iid ι).E (fun ω => max ((∑ i, f i (ω i))-T) 0) ≤
      Real.sqrt (Fintype.card ι) * L := by
  let D := P.iid ι
  let z (ω : ι → α) := max ((∑ i, f i (ω i))-T) 0
  have h1 : D.E z ^ 2 ≤ D.E (fun ω => z ω ^ 2) := by
    have h := D.nonneg fun ω => sq_nonneg (z ω - D.E z)
    rw [D.centered_sq z] at h
    exact sub_nonneg.mp h
  have h2 : D.E (fun ω => z ω ^ 2) ≤
      D.E (fun ω => ((∑ i, f i (ω i)) - ∑ i, P.E (f i))^2) := by
    refine D.mono fun ω => ?_
    unfold z
    rw [max_def]
    split
    · simpa using sq_nonneg ((∑ i, f i (ω i)) - ∑ i, P.E (f i))
    · exact pow_le_pow_left₀ (by linarith) (sub_le_sub_left hT _) _
  have h3 (i : ι) : P.E (fun a => (f i a-P.E (f i))^2) ≤ L^2 := by
    rw [P.centered_sq]
    refine (sub_le_self _ (sq_nonneg _)).trans ?_
    calc
      _ ≤ P.E (fun _ => L^2) := P.mono fun a => pow_le_pow_left₀ (hf i a).1 (hf i a).2 _
      _ = _ := P.const _
  have h4 := h1.trans h2
  unfold D at h4
  rw [P.variance f] at h4
  have h5 : (P.iid ι).E z ^ 2 ≤ (Real.sqrt (Fintype.card ι) * L)^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact h4.trans (by simpa using sum_le_sum (s:=univ) fun i _ => h3 i)
  exact le_of_sq_le_sq h5 (mul_nonneg (Real.sqrt_nonneg _) hL)

namespace Draw
variable {g : Gaps} (P : Draw g) {σ : ι → ℝ}

def plan (pg : Positive g) (hs : ∀ i, 0 < σ i) (ω : ι → P.α) : Batch ι where
  u i := σ i * P.Y (ω i)
  v i := σ i * P.X (ω i) * bit (ω i = P.last)
  split i := by
    have hp := mul_pos (hs i) ((P.hits (ω i)).pos pg)
    by_cases h : ω i = P.last
    · right; simp [Y,h] at hp ⊢; exact hp
    · left; simp [Y,h,hp]

omit [Fintype ι] [DecidableEq ι] in
theorem plan_p (pg : Positive g) (hs : ∀ i, 0 < σ i) (ω : ι → P.α) :
    (P.plan pg hs ω).p = P.old σ ω := by
  funext i
  by_cases h : ω i = P.last <;> simp [Batch.p,plan,old,Y,h]

theorem big (pg : Positive g) (hs : ∀ i, 0 < σ i) :
    (P.law.iid ι).E (fun ω => ∑ i, bit (0 < (P.plan pg hs ω).v i)) =
      (Fintype.card ι:ℝ) * P.π := by
  have hx (ω : ι → P.α) (i : ι) : (0 < (P.plan pg hs ω).v i) ↔ ω i = P.last := by
    by_cases h : ω i = P.last
    · exact iff_of_true (by
        change 0 < σ i * P.X (ω i) * bit (ω i = P.last)
        rw [bit_yes h,mul_one];exact mul_pos (hs i) ((P.hits _).pos pg)) h
    · simp [plan,h]
  have he (i : ι) : (P.law.iid ι).E (fun ω => bit (ω i = P.last)) = P.π :=
    (P.law.marginal i (fun a => bit (a=P.last))).trans (P.law.atom _)
  simp only [hx,Law.sumE,he]
  simp

theorem small {L T : ℝ} (pg : Positive g) (hs : ∀ i, 0 < σ i)
    (hL : 0 ≤ L) (hu : ∀ i a, σ i*P.X a ≤ L) (ht : P.start σ ≤ T) :
    (P.law.iid ι).E (fun ω => max ((P.plan pg hs ω).Z-T) 0) ≤
      Real.sqrt (Fintype.card ι) * L := by
  apply P.law.excess (fun i a => σ i * P.Y a) hL
  · intro i a
    by_cases h : a = P.last
    · simp [Y,h,hL]
    · simp only [Y,ite_eq_right h]
      exact ⟨(mul_pos (hs i) ((P.hits a).pos pg)).le,hu i a⟩
  · simp only [Law.scale,← sum_mul]
    exact (P.start_lb σ).trans ht

variable [LinearOrder ι] {κ : Type} [Fintype κ] [LinearOrder κ] (s : Stream κ)

theorem avg_offline {L a : ℝ} (pg : Positive g) (hs : ∀ i, 0 < σ i)
    (ha : 0 < a) (hl : ∀ i z, a ≤ σ i*P.X z)
    (hL : 0 ≤ L) (hu : ∀ i z, σ i*P.X z ≤ L) (ht : P.start σ ≤ s.T) :
    (P.law.iid ι).E (fun ω => (s.inject (P.plan pg hs ω).run).flow (s.r ι)) ≤
      (Fintype.card ι : ℝ)*((Fintype.card ι:ℝ)*L) +
        s.dur * ((Fintype.card ι:ℝ)*P.π + 2 + Real.sqrt (Fintype.card ι) * L / a) := by
  let D := P.law.iid ι
  have h := D.mono fun ω => s.offline (P.plan pg hs ω) ha
    (fun i => by rw [P.plan_p pg hs]; exact hl i _)
  have hh : D.E (fun ω => ∑ i, (P.plan pg hs ω).p i) ≤ (Fintype.card ι : ℝ)*L := by
    conv => rhs; rw [← D.const ((Fintype.card ι:ℝ)*L)]
    refine D.mono fun ω => ?_
    rw [P.plan_p pg hs]
    simpa [old] using sum_le_sum (s:=univ) fun i _ => hu i (ω i)
  rw [Law.add,Law.scale,Law.scale,Law.add,Law.add,Law.const,Law.div,P.big] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (P.small pg hs hL hu ht) ha.le)) s.dn))

end Draw
end OFT
