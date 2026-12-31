import RP.SF165.Rate.Actual
import RP.SF165.Rate.Bounds

/-! Every authorized average keeps the entire menu contract, not only the
projections used by the last-position inequalities. -/
namespace R65.Rate
open Cfg
variable {m : W3} {k : Role} {P : Plan}
section
attribute [local simp] Plan.avg Plan.half Plan.rest W3.avg_add W3.avg_sub W3.avg_mul
  W3.avg_const W3.avg_div W3.avg_neg

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem shape_avg (hm : m.Good) {p : Three Plan} (h : ∀ i, (p i).shape k) :
    (Plan.avg m p).shape k := by
  unfold Plan.shape at h ⊢
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => -a)
      (g:=fun i => 2*(p i).c) (fun i => (h i).1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => (p i).c)
      (g:=fun i => K) (fun i => (h i).2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 0)
      (g:=fun i => (p i).x) (fun i => (h i).2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 0)
      (g:=fun i => (p i).y) (fun i => (h i).2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 0)
      (g:=fun i => (p i).z) (fun i => (h i).2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 0)
      (g:=fun i => (p i).L) (fun i => (h i).2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 0)
      (g:=fun i => (p i).D) (fun i => (h i).2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => (p i).D)
      (g:=fun i => 3) (fun i => (h i).2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 0)
      (g:=fun i => (p i).J) (fun i => (h i).2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 0)
      (g:=fun i => (p i).lam) (fun i => (h i).2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 0)
      (g:=fun i => (p i).U) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 0)
      (g:=fun i => (p i).ell) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 0)
      (g:=fun i => (p i).rho) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 0)
      (g:=fun i => (p i).g2) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => active)
      (g:=fun i => (p i).x+(p i).y) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => (p i).x+(p i).y)
      (g:=fun i => o) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa using m.avg_mono hm (f:=fun i => (p i).c)
      (g:=fun i => (p i).x+(p i).D) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa using m.avg_mono hm (f:=fun i => 2*(p i).c)
      (g:=fun i => 2*(p i).x+(p i).D) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa using m.avg_mono hm (f:=fun i => 4*(p i).lam)
      (g:=fun i => (p i).rest) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 3*(p i).L)
      (g:=fun i => 1) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 3*(p i).J)
      (g:=fun i => 1) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => doc)
      (g:=fun i => (p i).half) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => (p i).z)
      (g:=fun i => 21/100) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => (p i).z)
      (g:=fun i => r*floorv) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => (p i).z)
      (g:=fun i => 2*(C-2*o)) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa using m.avg_mono hm (f:=fun i => 6*(p i).rho)
      (g:=fun i => (p i).ell) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa using m.avg_mono hm (f:=fun i => (p i).rho)
      (g:=fun i => (p i).far) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa using m.avg_mono hm (f:=fun i => 2*(p i).far)
      (g:=fun i => (p i).z) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa using m.avg_mono hm (f:=fun i => 3*(p i).far)
      (g:=fun i => (p i).ell) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa using m.avg_mono hm (f:=fun i => (p i).z+(p i).U+(p i).ell+2*(p i).far)
      (g:=fun i => 2*(p i).D) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 12*(p i).g1)
      (g:=fun i => a+(p i).c) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => -12*(p i).g1)
      (g:=fun i => a+(p i).c) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 12*(p i).g2)
      (g:=fun i => a+(p i).c) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · simpa [W3.avg_const hm] using m.avg_mono hm (f:=fun i => 2*(p i).x+(p i).rest+(p i).U+4*(p i).ell/3)
      (g:=fun i => 2*o) (fun i => (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · intro hk
    have he (i) := (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk
    exact ⟨avg_eq_const hm (f:=fun i => (p i).y) (fun i => (he i).1),
      m.le_avg hm (f:=fun i => (p i).c) (fun i => (he i).2)⟩
  · intro hk
    have he (i) := (h i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hk
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · exact avg_eq_const hm (f:=fun i => (p i).z) (fun i => (he i).1)
    · exact avg_eq_const hm (f:=fun i => (p i).ell) (fun i => (he i).2.1)
    · exact avg_eq_const hm (f:=fun i => (p i).rho) (fun i => (he i).2.2.1)
    · exact avg_eq_const hm (f:=fun i => (p i).far) (fun i => (he i).2.2.2.1)
    · exact avg_eq_const hm (f:=fun i => (p i).L) (fun i => (he i).2.2.2.2.1)
    · exact avg_eq_const hm (f:=fun i => (p i).J) (fun i => (he i).2.2.2.2.2.1)
    · exact avg_eq_const hm (f:=fun i => (p i).lam) (fun i => (he i).2.2.2.2.2.2.1)
    · exact avg_eq_const hm (f:=fun i => (p i).g1) (fun i => (he i).2.2.2.2.2.2.2.1)
    · exact avg_eq_const hm (f:=fun i => (p i).g2) (fun i => (he i).2.2.2.2.2.2.2.2)
end

theorem Permits.shape (hp : Permits k P) : P.shape k := by
  induction hp with
  | atom h => exact (menu_ok k _ h).1
  | combine hm _ ih => exact shape_avg hm ih

def maxCorrection := grid 54032620918319

theorem Permits.maxCorrection (hp : Permits k P) : P.c ≤ Rate.maxCorrection := by
  induction hp with
  | atom h =>
    have h₁ : ∀ Q ∈ menu k, Q.c ≤ Rate.maxCorrection := by cases k <;> decide +kernel
    exact h₁ _ h
  | combine hm _ ih => exact W3.avg_le hm ih

theorem Permits.spend_le (hp : Permits k P) : spend P.c ≤ bonusMax := by
  have h : spend P.c ≤ spend Rate.maxCorrection := by
    unfold spend
    refine max_le_max (max_le_max ?_ ?_) (max_le_max ?_ (max_le_max ?_ le_rfl)) <;>
      linarith only [hp.maxCorrection]
  exact h.trans (by decide +kernel)

end R65.Rate
