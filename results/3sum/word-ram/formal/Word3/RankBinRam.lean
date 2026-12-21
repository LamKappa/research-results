import Word3.RankTermRam

/-! Accumulate a fixed determinant test over a consecutive sequence of
equal-width histograms, with the number of buckets supplied at runtime. -/

namespace Word3.Rank.Terms
open Word3.Ram DotRam Finset

variable {Y : Type} {N s w H b k c step : ℕ} {m u : Store} {count : ℕ → Y → ℕ} {off : Y → ℕ}

def sweep (off : Y → ℕ) (l : List (Fin k → Y)) : Code :=
  .loop 37 (.seq (sumCode off l)
    (.seq (.atom (.bin 40 .add 40 38)) (.atom (.bin 37 .sub 37 39))))

def ticks (N L k : ℕ) := N*(L*(k*68+34)+39)+3

structure Bins (m : Store) (s b step N H : ℕ) (off : Y → ℕ) (count : ℕ → Y → ℕ) : Prop where
  base : m 40 = b
  left : m 37 = N
  jump : m 38 = step
  one : m 39 = 1
  lo : 45 ≤ b
  hi : b+N*step ≤ s
  bound : ∀ j < N, ∀ y, count j y ≤ H
  offset : ∀ y, off y < step
  values : ∀ j < N, ∀ y, m (b+j*step+off y) = ↑(count j y)

theorem sweep_run (I : Store) (r : ℕ) (hs : s ≤ w) (h : Bins m s b step N H off count)
    (l : List (Fin k → Y)) (hH : 1 ≤ H) (hv : H ≤ w) (hpow : H^k ≤ w)
    (hN : N ≤ w) (hc : m 41 = c) (hw : c + N*(l.length*H^k) ≤ w) :
    ∃ out, Run I r s w (sweep off l) m out (ticks N l.length k) ∧ keep 37 m out ∧
      out 41 = ↑(c + ∑ j ∈ range N, value (count j) l) ∧ out 40 = ↑(b+N*step) := by
  have hlo := h.lo
  have hhi := h.hi
  induction N generalizing b c m count with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero,sum_range_zero,ticks,Nat.zero_add]
    exact ⟨m,.stop (by omega) (by simpa using h.left),fun _ _ => rfl,hc,h.base⟩
  | succ N ih =>
    rw [Nat.succ_mul] at hhi hw
    have initial : Input m s b H off (count 0) := by
      refine ⟨h.base, by omega,h.bound 0 (by omega),?_,?_⟩
      · intro y
        have := h.offset y
        omega
      · intro y
        simpa using h.values 0 (by omega) y
    obtain ⟨v,rv,kv,hv'⟩ := sum_run I r hs initial l hH hv hpow hc (by omega)
    let y := set v 40 (↑(b+step) : ℤ)
    let z := set y 37 N
    have r₁ : Run I r s w (.atom (.bin 40 .add 40 38)) v y 16 :=
      atom_value (i := .bin 40 .add 40 38) (z := ↑(b+step))
        (by simp [Instr.access];omega) (by
          rw [Instr.value,kv 40 (by decide),kv 38 (by decide),h.base,h.jump,Op.eval];omega)
        (by rw [Int.natAbs_natCast];omega)
    have r₂ : Run I r s w (.atom (.bin 37 .sub 37 39)) y z 16 :=
      atom_value (i := .bin 37 .sub 37 39) (z := ↑N) (by simp [Instr.access];omega)
        (by simp [Instr.value,Op.eval,y,Ram.set,kv 37 (by decide),kv 39 (by decide),h.left,h.one])
        (by rw [Int.natAbs_natCast];omega)
    have kz : keep 37 m z := fun i hi => (set_ne _ _ (by omega)).trans
      ((set_ne _ _ (by omega)).trans (kv _ (by omega)))
    have small (i) (hi : i < 40) (hne : i ≠ 37) : z i = m i :=
      (set_ne _ _ hne).trans ((set_ne _ _ (by omega)).trans (kv _ (by omega)))
    have next : Bins z s (b+step) step N H off (fun j => count (j+1)) := by
      refine ⟨(set_ne _ _ (by decide)).trans (set_same _ _ _),set_same _ _ _,
        (small _ (by decide) (by decide)).trans h.jump,(small _ (by decide) (by decide)).trans h.one,
        by omega,by omega,fun j hj => h.bound (j+1) (by omega),h.offset,?_⟩
      intro j hj u
      have he := h.values (j+1) (by omega) u
      rw [kz _ (by omega),show b+step+j*step=b+(j+1)*step by ring]
      exact he
    have hval : z 41 = ↑(c + value (count 0) l) :=
      (set_ne _ _ (by decide)).trans ((set_ne _ _ (by decide)).trans hv')
    have hb₀ := value_le (count 0) (h.bound 0 (by omega)) l
    obtain ⟨out,rr,kout,hresult,last⟩ := ih next (by omega) hval (by omega) (by omega) (by omega)
    refine ⟨out,?_,kz.chain kout,?_,?_⟩
    · have rbody := Run.seq rv (Run.seq r₁ r₂)
      have run := Run.next (i := 37) (by omega : 37 < s) (by rw [h.left];omega : m 37 ≠ 0)
        rbody rr
      rw [show ticks (N+1) l.length k =
          (l.length*(k*68+34)+1+(16+16+1)+1)+ticks N l.length k+4 by
        unfold ticks
        ring]
      exact run
    · rw [sum_range_succ',hresult]
      congr 1
      omega
    · rw [last,Nat.succ_mul]
      omega

variable [Fintype Y] [DecidableEq Y]

theorem sweep_histograms (I : Store) (r : ℕ) (hs : s ≤ w)
    (h : Bins m s b step N H off count) (E : Enum Y) (pay : (Fin k → Y) → ℕ)
    (hpay : ∀ t, pay t ≤ 1) (hH : 1 ≤ H) (hv : H ≤ w) (hpow : H^k ≤ w)
    (hN : N ≤ w) (hc : m 41 = c) (hw : c + N*((Fintype.card Y)^k*H^k) ≤ w) :
    ∃ out t, Run I r s w (sweep off (chosen E pay)) m out t ∧
      t ≤ ticks N ((Fintype.card Y)^k) k ∧ keep 37 m out ∧
      out 41 = ↑(c + ∑ j ∈ range N, fromHistogram (count j) pay) := by
  have hlen := chosen_le E pay
  have bound := (Nat.add_le_add_left (Nat.mul_le_mul_left N (Nat.mul_le_mul_right (H^k) hlen)) c).trans hw
  obtain ⟨out,rr,he,hval,_⟩ := sweep_run I r hs h (chosen E pay) hH hv hpow hN hc bound
  refine ⟨out,_,rr,?_,he,?_⟩
  · unfold ticks
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ hlen) _)) _
  · simpa only [fun j => value_eq E (count j) pay hpay] using hval

end Word3.Rank.Terms
