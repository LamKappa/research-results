import OBP.Advance
import OBP.Points
import OBP.Seed

namespace OBP

/-- A finite iteration bound: the natural number k covers the current deficit.
If there is a deficit, the auxiliary potential makes another phase legal. -/
theorem State.stop {A : Online} {N : ℕ} {q C : ℝ}
    (hq : 0 < q) (hu : q ≤ 1/39) (hn : 1/3=(N:ℝ)*q)
    (w : State A q) (hj : 1 ≤ w.J) (hQ : C+3 ≤ w.Q) :
    ∃ z : State A q, vol (w.xs : Bin) ≤ vol (z.xs : Bin) ∧
      1 ≤ z.J ∧ C+2 ≤ z.P := by
  have hδ : 0 < 3*q/7 := by positivity
  obtain ⟨k,hk⟩ := exists_nat_gt ((C+2-w.P)/(3*q/7))
  replace hk := (div_lt_iff₀ hδ).mp hk
  induction k generalizing w with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hk
    exact ⟨w,le_rfl,hj,by linarith⟩
  | succ k ih =>
    by_cases hp : C+2 ≤ w.P
    · exact ⟨w,le_rfl,hj,hp⟩
    have ready : 2 ≤ w.J := by unfold Q at hQ; linarith
    obtain ⟨v,hv,hj',hp',hQ'⟩ := w.advance hq hu hn ready
    rw [Nat.cast_succ] at hk
    obtain ⟨z,hz,rest⟩ := ih v hj' (hQ.trans hQ') (by linarith)
    exact ⟨z,hv.trans hz,rest⟩

theorem State.close {A : Online} {m N : ℕ} {r C q : ℝ}
    (hq : 0 < q) (hu : q ≤ 1/39) (hn : 1/3=(N:ℝ)*q) (hr : r < rate q)
    (w : State A q) (hv : (m:ℝ) ≤ vol (w.xs : Bin)) (hj : 1 ≤ w.J)
    (hp : C+2 ≤ w.P) : Win A r C m := by
  unfold J at hj
  obtain ⟨R,hR,hpack⟩ := stock_pack hq hn (by linarith) w.tiny w.medium (by linarith) w.spans
  obtain ⟨ys,p,hvalid,hy,hc,hcard,hw⟩ := w.g.points hq (by linarith) R
  have offline : Pack (w.B + R) (ys : Bin) := by
    rw [hy,w.partition,add_assoc]
    exact w.early.combine (hpack p hcard hw)
  have hopt : (opt ys:ℝ) ≤ w.B + (R:ℝ) := by exact_mod_cast opt_le offline
  have hvol := (opt_pack hvalid).volume
  have hnneg : 0 ≤ vol p := part_nonneg hvalid (by
    intro x hx; rw [hy]; exact Multiset.mem_add.mpr (.inr hx))
  rw [hy,vol_add] at hvol
  refine ⟨ys,hvalid,?_,?_⟩
  · exact_mod_cast (show (m:ℝ) ≤ opt ys by linarith)
  have hr0 : 0 < rate q := by unfold rate; linarith
  have hrR := mul_le_mul_of_nonneg_right
    (show rate q - 1 ≤ 9/7*(1-q) by unfold rate; linarith) (Nat.cast_nonneg (α:=ℝ) R)
  have bound := (mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg (α:=ℝ) (opt ys))).trans
    (mul_le_mul_of_nonneg_left hopt hr0.le)
  unfold P at hp
  rw [hc,Nat.cast_add]
  linarith only [hp,hR,hq,hrR,bound]

theorem lower : Lower := by
  intro A r C m hr
  obtain ⟨N,M,q,hq,hu,hn,hgrid,hr',hm,hC⟩ := params r C m hr
  rcases seed A r C m N M q hq hu hn hgrid hr' hm hC with win | ⟨w,hv,hj,hQ⟩
  · exact win
  obtain ⟨z,hv',hj',hp⟩ := State.stop hq hu hn w hj hQ
  exact State.close hq hu hn hr' z (hv.trans hv') hj' hp

end OBP
