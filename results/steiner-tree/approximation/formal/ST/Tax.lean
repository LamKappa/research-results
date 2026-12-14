import ST.Unit
import KSum.Physical
/-! A tax on right-chain users only. Old load t may fall by an
arbitrarily large amount, in one batch of simultaneous retirements. -/
namespace ST.Local
open KSum

def delta (d t : ℕ) : ℚ :=
  if t ≤ 3 then 0 else (tax d (t-1)+gap t) / ↑(d+(t-2):ℕ)

def cap (t : ℕ) := inv (max 3 t)

theorem delta_nn (d t : ℕ) : 0 ≤ delta d t := by
  rw [delta]
  split
  · exact le_rfl
  exact div_nonneg (add_nonneg (tax_nn ..) (gap_nn (by omega))) (by positivity)

theorem tax_delta (d t : ℕ) : tax d t = (↑(t-2:ℕ):ℚ) * delta d t := by
  rcases t with _|n
  · simp [delta,tax]
  by_cases u : n+1 ≤ 3
  · rw [tax,delta,ite_eq_left u,ite_eq_left u,mul_zero]
  rw [tax_rec d n (by omega),delta,ite_eq_right u,Nat.add_sub_cancel,
    show n+1-2=n-1 by omega]
  ring

theorem delta_step (d t : ℕ) (h : 3≤t) :
    (↑(d+(t-1):ℕ):ℚ) * delta d (t+1) = tax d t + gap (t+1) := by
  rw [delta,ite_eq_right (by omega),Nat.add_sub_cancel,show t+1-2=t-1 by omega]
  exact mul_div_cancel₀ _ (by exact_mod_cast (show d+(t-1) ≠ 0 by omega))

theorem cap_step (d t : ℕ) (h : 2≤t) :
    cap t - cap (t+1) + tax d t - tax d (t+1) = d*delta d (t+1) := by
  by_cases e : t=2
  · subst t
    simp [tax,cap,delta]
  have z := delta_step d t (by omega)
  rw [Nat.cast_add,gap_next] at z
  rw [tax_delta d (t+1),show t+1-2=t-1 by omega,cap,cap,max_eq_right (by omega : 3≤t),
    max_eq_right (by omega : 3≤t+1)]
  linarith

theorem cap_le {s t} (h : s≤t) : cap t ≤ cap s :=
  inv_le (by omega) (max_le_max le_rfl h)

theorem delta_bound {d : ℕ} (hd : 3≤d) (t : ℕ) (ht : 1 ≤ t) : delta d t ≤ gap (t+1) := by
  rcases t with _|t
  · omega
  clear ht
  induction t with
  | zero =>
    rw [delta,ite_eq_left (by decide)]
    exact gap_nn (by decide)
  | succ n ih =>
    by_cases sm : n+1+1 ≤ 3
    · rw [delta,ite_eq_left sm];exact gap_nn (by omega)
    let m := n+1
    have h : 3≤m := by unfold m;omega
    have step : (↑(d+(m-1):ℕ):ℚ)*delta d (m+1) = (↑(m-2:ℕ):ℚ)*delta d m + gap (m+1) := by
      rw [delta_step d m h,tax_delta]
    have delta1 : delta d m ≤ gap (m+1) := ih
    change delta d (m+1) ≤ gap (m+1+1)
    have z : (0:ℚ) < ↑(d+(m-1):ℕ) := by exact_mod_cast (show 0<d+(m-1) by omega)
    apply le_of_mul_le_mul_left _ z
    rw [step]
    have e : (↑(m-2:ℕ):ℚ)*gap (m+1) + gap (m+1) ≤ (↑(d+(m-1):ℕ):ℚ)*gap (m+1+1) := by
      have pm : (0:ℚ) < m := by exact_mod_cast (show 0<m by omega)
      have e1 : (↑(m-2:ℕ):ℚ) = m-2 := by rw [Nat.cast_sub (by omega)];norm_num
      have e2 : (↑(d+(m-1):ℕ):ℚ) = d + ((m:ℚ)-1) := by
        rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one]
      rw [e1,e2,gap_form (by omega),gap_form (by omega),Nat.cast_succ m]
      have k : (3:ℚ) ≤ d := by exact_mod_cast hd
      field_simp
      nlinarith
    exact (add_le_add_left (mul_le_mul_of_nonneg_left delta1 (Nat.cast_nonneg _)) _).trans e

theorem delta_rel {d s t : ℕ} (hd : 3≤d) (hs : 2≤s) (le : s≤t) :
    delta d s - delta d t ≤ inv s - inv t := by
  rcases le.eq_or_lt with e|u
  · rw [e];simp
  have a := delta_bound hd s (by omega)
  rw [gap_next] at a
  linarith [delta_nn d t,inv_le (m:=t) (n:=s+1) (by omega) u]

theorem hm_cast (n : ℕ) : (hm n:ℝ) = H n := by
  induction n with
  | zero => simp [hm]
  | succ n ih =>
    rw [hm_step,H_succ,Rat.cast_add,ih]
    simp [inv]

def extra (t s : ℕ) : ℚ := hm t - hm s - ↑(t-s:ℕ)*inv t

theorem extra_nn {t s : ℕ} (h : s≤t) : 0 ≤ extra t s := by
  have z : (0:ℝ) ≤ (extra t s:ℝ) := by
    simp only [extra,Rat.cast_sub,Rat.cast_natCast,hm_cast,inv,
      Rat.cast_div,mul_one_div]
    exact sub_nonneg.mpr (harmonic_drop h)
  exact_mod_cast z

theorem batch_tax {d s t : ℕ} (hd : 3≤d) (hs : 2≤s) (le : s≤t) :
    cap s - cap t + tax d s - tax d t ≤
      d * (↑(t-s:ℕ)*delta d t + extra t s) := by
  induction le using Nat.decreasingInduction with
  | self => simp [extra]
  | @of_succ i lt ih =>
    specialize ih (by omega)
    have p := delta_rel hd (show 2 ≤ i+1 by omega) lt
    have k := mul_le_mul_of_nonneg_left p (Nat.cast_nonneg d)
    have eq : t-i = t - (i+1) + 1 := by omega
    rw [extra,eq,Nat.cast_succ]
    rw [extra,hm_step i] at ih
    linarith [cap_step d i hs]
end ST.Local
