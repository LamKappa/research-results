import OBP.Advance
import OBP.Points
import OBP.Seed
import OBP.Patterns

/-! Version 2 shares termination and final completion between the original
and parametric adversaries. Every output includes its actual size bound. -/
namespace OBP

theorem State.stop {A : Online} {d : Plan} {C : ℝ}
    (h : d.Bounds) (ph : d.Phases) (w : State A d)
    (hj : 1 ≤ w.J) (hQ : C+2+2*d.bonus ≤ w.Q) :
    ∃ z : State A d, vol (w.xs : Bin) ≤ vol (z.xs : Bin) ∧
      1 ≤ z.J ∧ C+2 ≤ z.P := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((C+2-w.P)/d.gain)
  replace hk := (div_lt_iff₀ h.gain).mp hk
  induction k generalizing w with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hk
    exact ⟨w,le_rfl,hj,by linarith⟩
  | succ k ih =>
    by_cases hp : C+2 ≤ w.P
    · exact ⟨w,le_rfl,hj,hp⟩
    have ready : 2 ≤ w.J := by
      unfold Q at hQ
      by_contra! hh
      linarith [mul_le_mul_of_nonneg_left hh.le h.bonus]
    obtain ⟨v,hv,hj',hp',hQ'⟩ := w.advance h ph ready
    rw [Nat.cast_succ] at hk
    obtain ⟨z,hz,rest⟩ := ih v hj' (hQ.trans hQ') (by linarith)
    exact ⟨z,hv.trans hz,rest⟩

theorem State.close {A : Online} {m : ℕ} {d : Plan} {r C : ℝ}
    (h : d.Bounds) (hs : d.PackStock) (hr : r < d.ρ)
    (w : State A d) (hv : (m:ℝ) ≤ vol (w.xs : Bin)) (hj : 1 ≤ w.J)
    (hp : C+2 ≤ w.P) : WinAt A d.cap r C m := by
  unfold J at hj
  obtain ⟨R,hR,hpack⟩ := hs w.s w.m w.tiny w.medium (by linarith)
  obtain ⟨ys,p,hvalid,hy,hc,hcard,hw⟩ := w.g.points h.pos (h.small.trans h.unit) R
  have offline : Pack (w.B + R) (ys : Bin) := by
    rw [hy,w.partition,add_assoc]
    exact w.early.combine (finish_reserve hpack w.spans p hcard hw)
  have hopt : (opt ys:ℝ) ≤ w.B + (R:ℝ) := by exact_mod_cast opt_le offline
  have hvol := (opt_pack hvalid).volume
  have hnneg : 0 ≤ vol p := part_nonneg hvalid (by
    intro x hx; rw [hy]; exact Multiset.mem_add.mpr (.inr hx))
  rw [hy,vol_add] at hvol
  refine ⟨ys,hvalid,?_,?_,?_⟩
  · intro x hx
    change x ∈ (ys : Bin) at hx
    rw [hy] at hx
    rcases Multiset.mem_add.mp hx with hx|hx
    · exact w.bounded x hx
    · exact (hw x hx).2.2.2.le.trans h.small
  · exact_mod_cast (show (m:ℝ) ≤ opt ys by linarith)
  have hrR := mul_le_mul_of_nonneg_right h.late (Nat.cast_nonneg (α:=ℝ) R)
  have bound := (mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg (α:=ℝ) (opt ys))).trans
    (mul_le_mul_of_nonneg_left hopt h.rate.le)
  unfold P at hp
  rw [hc,Nat.cast_add]
  linarith only [hp,mul_lt_mul_of_pos_left hR h.charge,h.rounding,hrR,bound]

theorem runAdversary (A : Online) {d : Plan} {r C : ℝ} {m G M : ℕ}
    (h : d.Bounds) (ph : d.Phases) (hs : d.PackStock) (hr : r < d.ρ)
    (unit : (G:ℝ)*d.u = 1) (hgrid : (3*(M:ℝ))*d.u ≤ 1)
    (hm : m ≤ M) (hM : 2 ≤ (M:ℝ)) (stop : r*M+C < 3*(M:ℝ))
    (start : C+2+2*d.bonus ≤ (M:ℝ)-d.ρ-(d.γ-d.bonus)*(M-1)) :
    WinAt A d.cap r C m := by
  rcases seed A h r C m G M unit hgrid hm hM stop with win | ⟨w,hv,hj,hQ⟩
  · exact win
  obtain ⟨z,hv',hj',hp⟩ := State.stop h ph w hj (start.trans hQ)
  exact State.close h hs hr z (hv.trans hv') hj' hp

/-- Choose the original grid also to fit a given cap. Raising the target
inside params forces 12q < 2(η - 1/3), hence even the largest y fits. -/
theorem above_third (A : Online) (η r C : ℝ) (m : ℕ) (hη : 1/3 < η)
    (hr : r < 16/7) : WinAt A η r C m := by
  obtain ⟨N,M,q,hq,hu,hn,hgrid,hr',hm,hC⟩ :=
    params (max r (16/7-2*(η-1/3))) C m (max_lt hr (by linarith))
  obtain ⟨hrr,hcut⟩ := max_lt_iff.mp hr'
  have cap : 1/3+6*q ≤ η := by unfold rate at hcut; linarith
  have hb : (standard q).Bounds := by
    constructor <;> simp only [standard,rate]
    · exact hq
    · linarith
    · linarith
    · rintro x (rfl|rfl) <;> linarith
    all_goals linarith
  have ph : (standard q).Phases :=
    fun S start step => patterns S start step N q hq hu hn
  have stock : (standard q).PackStock := by
    intro s z hs hz hf
    simp only [standard] at hf
    exact reserve_stock (q := q) hq hn (by linarith) hs hz (by linarith)
  have hM : 2 ≤ (M:ℝ) := by linarith [le_max_right C 0]
  have unit : (↑(3*N):ℝ)*(standard q).u = 1 := by
    simp only [standard,Nat.cast_mul,Nat.cast_ofNat]; linarith
  have halt : r*M+C < 3*(M:ℝ) := by
    linarith [mul_lt_mul_of_pos_right hr (show 0 < (M:ℝ) by linarith),le_max_left C 0]
  obtain ⟨xs,hv,hs,ho,ha⟩ := runAdversary A hb ph stock hrr unit hgrid hm hM halt
    (by simp only [standard,rate]; linarith [le_max_left C 0])
  exact ⟨xs,hv,fun x hx => (hs x hx).trans cap,ho,ha⟩

theorem lower : Lower := by
  intro A r C m hr
  obtain ⟨xs,hv,_,ho,ha⟩ := above_third A 1 r C m (by norm_num) hr
  exact ⟨xs,hv,ho,ha⟩

end OBP
