import ST.Lane
/-! Harmonic surplus and the bid of a single copy. A request to
retire z users and the actual new load s are deliberately separate. -/
namespace ST.Deal
open Local
def diff (t s z : ℕ) : ℚ := hm t - hm s - (z:ℚ)*inv t

theorem diff_base {t s z : ℕ} (p : 1≤t) (e : s≤t+1) :
    ((t:ℚ) - s - z)*inv t ≤ diff t s z := by
  by_cases u : s≤t
  · have v := extra_nn u
    rw [extra,Nat.cast_sub u] at v
    unfold diff; linarith
  rw [show s=t+1 by omega,diff,hm_step,Nat.cast_succ]
  linarith [inv_le p (show t≤t+1 by omega)]

theorem diff_two {t s z : ℕ} (e : s+2≤t) :
    ((t:ℚ) - s - z)*inv t + gap t ≤ diff t s z := by
  have k : s ≤ t-2 := by omega
  have a := extra_nn k
  rw [extra,Nat.cast_sub k] at a
  have u : ((↑(t-2:ℕ):ℚ) - s)*inv t ≤ hm (t-2) - hm s := by
    by_cases v : s=t-2
    · rw [v];simp
    have x : (s:ℚ) ≤ ↑(t-2:ℕ) := by exact_mod_cast k
    exact (mul_le_mul_of_nonneg_left (inv_le (by omega : 1≤t-2) (by omega : t-2≤t))
      (sub_nonneg.mpr x)).trans (sub_nonneg.mp a)
  have ht (n : ℕ) (h : 1≤n) : hm n = hm (n-1) + inv n := by
    simpa [Nat.sub_add_cancel h] using hm_step (n-1)
  have ht2 := ht (t-1) (by omega)
  rw [show t-1-1=t-2 by omega] at ht2
  rw [Nat.cast_sub (by omega),Nat.cast_ofNat] at u
  rw [diff,gap,ht t (by omega)]
  linarith

namespace Lane

def lost (r : Flags) : Lane → ℕ
  | .p => r.a.toNat + r.b.toNat
  | .q => r.a.toNat
  | .l => r.a.toNat + r.b.toNat + r.c.toNat
  | .r => r.a.toNat + r.e.toNat
  | .x => r.c.toNat
  | .u => r.e.toNat

def after (r : Flags) : Outcome → Lane → ℕ
  | .plain,j => j.core - j.lost r
  | .restoreC,j => match j with
    | .p | .x => 1
    | .l => 2
    | _ => 0
  | .restoreE,j => match j with
    | .p | .l | .r | .u => 1
    | _ => 0
  | .slide,j => match j with
    | .p | .l | .u => 1
    | .q => 2
    | .r => 3
    | .x => 0
  | .back,j => match j with
    | .p => 2
    | .q | .r | .x => 1
    | .l => 3
    | .u => 0
  | .remap,j => match j with
    | .p => 2
    | .q | .x | .u => 1
    | .l => 3
    | .r => 0

theorem lost_le (j : Lane) (r : Flags) : j.lost r ≤ j.core := by
  have h (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have a := h r.a
  have b := h r.b
  have c := h r.c
  have e := h r.e
  cases j <;> simp only [lost,core] <;> omega

def bump (j : Lane) (u : Source) : Bool :=
  match j,u with
  | .l,.left | .r,.right | .r,.swapC | .l,.swapE | .l,.slide | .r,.turn => true
  | _,_ => false

/-- Signed excess of actual removals over requested removals. -/
def drift (j : Lane) (u : Source) : ℤ :=
  match j,u with
  | .p,.swapC | .q,.swapC | .r,.swapC | .p,.swapE | .q,.swapE | .l,.swapE
  | .p,.slide | .l,.slide | .u,.back | .r,.turn => 1
  | .x,.swapC | .u,.swapE | .q,.slide | .r,.slide | .p,.back | .q,.back | .l,.back
  | .p,.turn | .q,.turn | .l,.turn => -1
  | _,_ => 0

theorem accounting (j : Lane) (r : Flags) (o : Outcome) (u : Source)
    (h : possible r o u) :
    j.after r o ≤ j.core+1 ∧
    (j.core:ℤ) - ↑(j.after r o) - ↑(j.lost r) = j.drift u ∧
    (j.bump u → j.after r o+2 ≤ j.core) := by
  have z := lost_le j r
  cases u with
  | zero =>
    change o = .plain at h
    subst o
    cases j <;> simp only [after,drift,bump,Bool.false_eq_true,false_implies,and_true] <;> omega
  | left =>
    obtain ⟨rfl,k⟩ := h
    cases j <;> simp only [after,drift,bump,Bool.false_eq_true,false_implies,and_true,
      true_implies,core,lost] at * <;> omega
  | right =>
    obtain ⟨rfl,k,l⟩ := h
    cases j <;> simp only [after,drift,bump,Bool.false_eq_true,false_implies,and_true,
      true_implies,core,lost,k,l,Bool.toNat_true] at * <;> omega
  | swapC | swapE | slide | back | turn =>
    obtain ⟨rfl,rfl⟩ := h
    cases j <;> decide

/-- n is the old number of other users and k the number remaining.
On the top two segments there are none. -/
def Changed (j : Lane) (r : Flags) (o : Outcome) (t z s : ℕ) :=
  ∃ n k : ℕ, k ≤ n ∧ t = n+j.core ∧ z = n-k+j.lost r ∧ s = k+j.after r o

def raw (j : Lane) (t : ℕ) (u : Source) : ℚ :=
  (j.drift u:ℚ) * inv t + if j.bump u then gap t else 0

theorem raw_le {j : Lane} {r : Flags} {o : Outcome} {u : Source} {t z s : ℕ}
    (ok : possible r o u) (h : j.Changed r o t z s) : j.raw t u ≤ diff t s z := by
  obtain ⟨n,k,hk,rfl,rfl,rfl⟩ := h
  obtain ⟨a,b,c⟩ := accounting j r o u ok
  have e : (↑(n+j.core:ℕ):ℚ) - ↑(k+j.after r o:ℕ) - ↑(n-k+j.lost r:ℕ) = (j.drift u:ℚ) := by
    rw [←b];push_cast [hk];ring
  unfold raw
  rw [←e]
  split
  · rename_i hw
    have := c hw
    exact diff_two (by omega)
  rw [add_zero]
  exact diff_base (by have := core_pos j;omega) (by omega)

theorem small_slide {t z s : ℕ} (h : Lane.r.Changed ⟨false,false,true,false⟩ .slide t z s)
    (sm : t=2) : diff t s z = -(1/3:ℚ) := by
  obtain ⟨n,k,hk,rfl,rfl,rfl⟩ := h
  have a : n=0 := by change n+2=2 at sm;omega
  have b : k=0 := by omega
  rw [a,b]
  decide +kernel

end Lane
end ST.Deal
