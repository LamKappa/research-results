module

public import OFT.Stream
public import OFT.Expect

/-! The initial jobs are independent copies of a fixed finite law
multiplied by arbitrary scales chosen before any draw. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset Function

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]

theorem Law.atom (P : Law α) (z : α) :
    P.E (fun a => bit (a = z)) = P.w z := by
  unfold Law.E
  rw [sum_eq_single z]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

namespace Draw

variable {g : Gaps} (P : Draw g)

def π : ℝ := P.law.w P.last
def Y (a : P.α) : ℝ := by classical exact if a = P.last then (0:ℝ) else P.X a

theorem Ysplit (a : P.α) : P.X a = P.Y a + g.sum * bit (a = P.last) := by
  by_cases h : a = P.last
  · subst a; simp [Y,P.final]
  · simp [Y,h]

theorem mean : P.law.E P.X = P.law.E P.Y + g.sum * P.π := by
  have h := P.law.congr (f:=P.X) (g:=fun a => P.Y a + g.sum * bit (a=P.last)) P.Ysplit
  rw [h,Law.add,Law.scale,Law.atom];rfl

def old (σ : ι → ℝ) (ω : ι → P.α) (i : ι) := σ i * P.X (ω i)
def start (σ : ι → ℝ) : ℝ := ⌈(∑ i, σ i) * P.law.E P.Y⌉₊

omit [DecidableEq ι] in
theorem start_nat (σ : ι → ℝ) : NatTime (P.start σ) := ⟨_,rfl⟩
omit [DecidableEq ι] in
theorem start_lb (σ : ι → ℝ) : (∑ i, σ i) * P.law.E P.Y ≤ P.start σ :=
  Nat.le_ceil _

omit [DecidableEq ι] in
theorem start_ub (pg : Positive g) {σ : ι → ℝ} (hs : ∀ i, 0 < σ i) :
    P.start σ ≤ (∑ i, σ i) * P.law.E P.Y + 1 := by
  have h : 0 ≤ P.law.E P.Y := by
    apply P.law.nonneg
    intro a;unfold Y;split
    · exact le_rfl
    · exact ((P.hits a).pos pg).le
  exact (Nat.ceil_lt_add_one (mul_nonneg (sum_nonneg fun i _ => (hs i).le) h)).le

theorem avg_old (σ : ι → ℝ) :
    (P.law.iid ι).E (fun ω => ∑ i, P.old σ ω i) =
      (∑ i, σ i) * (P.law.E P.Y + g.sum * P.π) := by
  simp only [old,Law.sumE,Law.scale,Law.marginal,←sum_mul,P.mean]

theorem scaled {H ξ l x : ℝ} (hr : P.Residual H ξ) (hl : 0 < l) (hx : 0 ≤ x) :
    P.law.E (fun a => max (l * P.X a - x) 0) ≤
      (l*H)*P.law.E (fun a => bit (x < l*P.X a)) + l*P.π*ξ := by
  have hb (a : P.α) : x < l*P.X a ↔ x/l < P.X a := by rw [div_lt_iff₀ hl,mul_comm]
  have he (a : P.α) : max (l * P.X a - x) 0 = l * max (P.X a - x/l) 0 := by
    rw [mul_max_of_nonneg _ _ hl.le,mul_zero,mul_sub,mul_div_cancel₀ _ hl.ne']
  simp only [he,hb,Law.scale,π]
  linarith [mul_le_mul_of_nonneg_left (hr (x/l) (div_nonneg hx hl.le)) hl.le]

variable {κ : Type} [Fintype κ] [LinearOrder κ] {σ : ι → ℝ} {s : Stream κ}
  {A : (ι → P.α) → Run (ι ⊕ κ)}

theorem residual_i {H ξ U : ℝ} (hr : P.Residual H ξ) (hs : ∀ i, 0 < σ i)
    (ha : ∀ ω, Feasible (s.r ι) (s.p (P.old σ ω)) (A ω))
    (hb : ∀ ω ν t, BlindUntil (A ω) (A ν) t)
    (hg : Positive g) (i : ι) (hu : σ i * H ≤ U) (t : ℝ) :
    (P.law.iid ι).E (fun ω => P.old σ ω i - (A ω).y (.inl i) t) ≤
      U * (P.law.iid ι).E (fun ω => bit (t < (A ω).C (.inl i))) + σ i * P.π * ξ := by
  rw [P.law.resample i, P.law.resample i (fun ω => bit (t < (A ω).C (.inl i)))]
  let D := P.law.iid ι
  conv => rhs; rhs; rw [←D.const (σ i*P.π*ξ)]
  rw [←Law.scale,←Law.add]
  apply Law.mono
  intro ω
  let x := (A (update ω i P.last)).y (.inl i) t
  have hx : 0 ≤ x := (ha _).nn _ _
  have he (a : P.α) : P.old σ (update ω i a) i - (A (update ω i a)).y (.inl i) t =
        max (σ i * P.X a - x) 0 ∧
      (t < (A (update ω i a)).C (.inl i) ↔ x < σ i * P.X a) := by
    have hh : P.X a ≤ g.sum := by
      obtain ⟨u,v,e,_,h⟩ := P.hits a
      rw [h,e,List.sum_append]
      exact le_add_of_nonneg_right (Positive.sum_nonneg fun z hz =>
        hg z (by rw [e]; exact List.mem_append_right _ hz))
    have le : s.p (P.old σ (update ω i a)) (.inl i) ≤
        s.p (P.old σ (update ω i P.last)) (.inl i) := by
      simp only [Stream.p,Sum.elim_inl,old,update_self,P.final]
      exact mul_le_mul_of_nonneg_left hh (hs i).le
    have same : ∀ j, j ≠ Sum.inl i →
        s.p (P.old σ (update ω i P.last)) j = s.p (P.old σ (update ω i a)) j := by
      rintro (j|j) h
      · have hj : j ≠ i := by simpa using h
        simp [Stream.p,old,update_of_ne hj]
      · rfl
    simpa only [Stream.p,Sum.elim_inl,old,update_self,x] using
      coupled (ha _) (ha _) _ le same (hb _ _) t
  simp only [fun a => (he a).1,fun a => (he a).2]
  exact (P.scaled hr (hs i) hx).trans (add_le_add
    (mul_le_mul_of_nonneg_right hu (P.law.nonneg fun _ => bit_nonneg _)) le_rfl)

end Draw
end OFT
