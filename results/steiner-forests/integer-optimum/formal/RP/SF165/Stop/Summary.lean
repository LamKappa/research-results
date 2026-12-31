import RP.SF165.Stop.Table

/-! The same data table and true transition kernels are used over the
whole horizon. No approximation enters the sums over states. -/

namespace R65.Stop
noncomputable section
open Finset Clock
open scoped Classical

namespace Table
variable {V X I : Type} {A : Flow V X} {x : X} {P T : ℚ} {e : Exposure}
    {q : Table V X I}

theorem Valid.middle (h : q.Valid A x P T e) (t j n : ℕ) (hj : n ≤ j) :
    (A.run t j x).eval (q.middle A) ≤
      z j*(T+e.S1-q.L) + z j*((1-z j/z n + z j/z n*U n)*e.H P -
        (1-z j/z n)*(q.D₂-q.Δ)) := by
  obtain ⟨_,hg,ha⟩ := h.trees
  have hb (i : I) (hi : i ∈ q.trees) :
      z j*((q.line i).cut.amount -
        (1-z j / z n)*((q.line i).H q.prize-((q.line i).d - (q.line i).slack)) -
        z j / z n*U n*(q.line i).H q.prize) ≤
      (A.run t j x).eval (q.line i).cut.gain := by
    have hh := ha i hi
    obtain ⟨_,hr⟩ := hh.recut
    rw [← hh.tail]
    exact Offer.middle_quote hg hr hh.nonneg t j n hj (hh.openSet.trans h.initial)
  unfold Table.middle
  rw [Mean.sub,Mean.sum,h.unspent]
  have hl := sum_le_sum hb
  simp only [← mul_sum,sum_sub_distrib,h.whole,h.tail] at hl
  unfold D₂ Δ
  linarith only [hl]

def price (q : Table V X I) (A : Flow V X) (T : ℚ) (e : Exposure) (j : ℕ) :=
  if j < Cfg.n then q.base A T e
  else if j < Cfg.m then q.middle A
  else q.last A (z (Cfg.N-j-1))

theorem Valid.cost (h : q.Valid A x P T e) (j : ℕ) :
    (A.run 0 j x).eval (q.price A T e j) ≤
      quote P T e q.L (q.D₁ T e) q.D₂ q.Δ j := by
  unfold price quote
  split
  · exact (h.early _ _).le
  next hj =>
    split
    · exact h.middle _ _ _ (le_trans (show Cfg.i ≤ Cfg.n by decide) (not_lt.mp hj))
    exact h.late _ _ (z_pos _).le

end Table

namespace Flow
variable {V X : Type} (A : Flow V X)

theorem sum_stage (book : ℕ → X → ℚ) (fee : ℕ → X → ℚ) (cap : ℕ → ℚ)
    (n : ℕ) (s : X) (δ : ℚ)
    (hs : ∀ j < n, ∀ x, (A.step j x).eval (book (j+1)) ≤ book j x + Cfg.h*fee j x + δ)
    (hc : ∀ j < n, (A.run 0 j s).eval (fee j) ≤ cap j) :
    (A.run 0 n s).eval (book n) ≤ book 0 s + n*δ + ∑ j ∈ range n, Cfg.h*cap j := by
  induction n with
  | zero => rw [zero,Nat.cast_zero,zero_mul,range_zero,sum_empty,add_zero,add_zero]
  | succ n ih =>
    have hle := ih (fun j hj => hs _ (Nat.lt_succ_of_lt hj))
      (fun j hj => hc _ (Nat.lt_succ_of_lt hj))
    rw [last,Nat.zero_add,sum_range_succ,Nat.cast_add,Nat.cast_one]
    refine le_trans ((A.run 0 n s).mono (hs n (Nat.lt_succ_self n))) ?_
    rw [Mean.add,Mean.const,Mean.add,Mean.mul]
    linarith only [hle,mul_le_mul_of_nonneg_left (hc _ (Nat.lt_succ_self n)) Cfg.h_pos.le]

theorem evidence {I : Type} {q : Table V X I} {s : X} {P T Z : ℚ} {e : Exposure}
    (ht : q.Valid A s P T e) (hp : P ≤ 2*T) (book : ℕ → X → ℚ)
    (hs : book 0 s ≤ 0)
    (hc : ∀ j < Cfg.N, ∀ x, (A.step j x).eval (book (j+1)) ≤
      book j x + Cfg.h*q.price A T e j x + 10*Cfg.h^2*P)
    (hz : Z ≤ (A.run 0 Cfg.N s).eval (fun y => book Cfg.N y + q.unspent A y)) :
    Evidence P T Z e := by
  obtain ⟨hl,hd,ha⟩ := ht.signs
  refine ⟨q.L,q.D₁ T e,q.D₂,q.Δ,hl,hd,ha,ht.degrees,?_⟩
  have hu := A.sum_stage book (q.price A T e)
    (quote P T e q.L (q.D₁ T e) q.D₂ q.Δ) Cfg.N s _ hc (fun j _ => ht.cost j)
  rw [Mean.add,ht.unspent] at hz
  have hh := mul_le_mul_of_nonneg_left hp
    (mul_nonneg (Nat.cast_nonneg (α:=ℚ) Cfg.N) (sq_nonneg Cfg.h))
  linarith only [hz,hu,hh,hs]

end Flow

end
end R65.Stop
