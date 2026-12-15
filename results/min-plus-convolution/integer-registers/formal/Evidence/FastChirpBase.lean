import Evidence.FastRun

namespace Evidence.Fast
open Net
variable {p s n : ℕ} {ξ : ZMod p}

def tri (a : ℕ) := a*(a-1)/2

theorem twice_tri (a : ℕ) : 2*tri a+a=a*a := by
  cases a with
  | zero => decide
  | succ a =>
    have h : (a+1)*a%2=0 := by
      rw [Nat.mul_mod]
      rcases show (a+1)%2=0 ∨ a%2=0 from by omega with h|h <;> simp [h]
    have := Nat.mod_add_div ((a+1)*a) 2
    simp only [tri,Nat.add_sub_cancel,Nat.mul_succ (a+1)]
    omega

theorem tri_sum (a b : ℕ) : tri (a+b) = tri a + tri b + a*b := by
  nlinarith [twice_tri (a+b),twice_tri a,twice_tri b]

def phase (ξ : ZMod p) (i : ℕ) := power ξ ((tri i).log2+1) (tri i)

theorem phase_eq (ξ : ZMod p) (i : ℕ) : phase ξ i = ξ^tri i :=
  power_eq _ _ _ Nat.lt_log2_self

theorem phase_bits {a k : ℕ} (h : a < 2^k) (hk : 1 ≤ k) :
    (tri a).log2+1 ≤ k+k := by
  by_cases he : tri a=0
  · rw [he]; simp; omega
  · have e : tri a < 2^(k+k) := by
      have hl : tri a ≤ a*a :=
        (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le _ _))
      rw [pow_add]
      exact hl.trans_lt (Nat.mul_lt_mul_of_lt_of_lt h h)
    exact (Nat.log2_lt he).mpr e

theorem phase_identity [Fact p.Prime] (h : ξ ≠ 0) (i a : ℕ) :
    phase ξ⁻¹ i*(phase ξ⁻¹ a*phase ξ (i+a)) = ξ^(i*a) := by
  simp only [phase_eq,tri_sum,pow_add,inv_pow]
  rw [← mul_assoc,← mul_inv,← mul_assoc,inv_mul_cancel₀
    (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ h)),one_mul]

def exponent (s : ℕ) := s.log2+2
abbrev len (s : ℕ) := 2^(exponent s)

theorem room (s : ℕ) : s+s < len s := by
  have h : s < 2^(s.log2+1) := Nat.lt_log2_self
  unfold len exponent
  rw [pow_succ]
  omega

theorem extent (s : ℕ) : len s ≤ 4*(s+1) := by
  have h : 2^s.log2 ≤ s+1 := by
    by_cases he : s=0
    · subst s; decide
    exact (Nat.log2_self_le he).trans (Nat.le_succ _)
  unfold len exponent
  rw [pow_add]
  omega

def rev (s t : ℕ) : Fin (s+1) := ⟨s-1-t,by omega⟩
def chosen (s : ℕ) (i : Fin s) : Fin (len s + len s) :=
  ⟨i.val+s-1, by have := room s; omega⟩

def before (s : ℕ) (ξ : ZMod p) : Net p (Fin (s+1)) (Fin (len s)) :=
  .row 1 (fun t _ => (rev s t.val, if t.val<s then phase ξ⁻¹ (rev s t.val).val else 0))

def after (s : ℕ) (ξ : ZMod p) : Net p (Fin (len s+len s)) (Fin s) :=
  .row 1 (fun i _ => (chosen s i,phase ξ⁻¹ i.val))

def fixed (s : ℕ) (ξ : ZMod p) : Vec p (len s) := fun t => phase ξ t.val

def plan (s : ℕ) (ξ : ZMod p) : Net p (Fin (s+1)) (Fin s) :=
  .seq (before s ξ) (.seq (kernel p (exponent s) (fixed s ξ)) (after s ξ))

def pad {R : Type} [Zero R] (s : ℕ) (x : ℕ → R) (a : Fin (s+1)) : R :=
  if a.val < s then x a.val else 0

def one {R : Type} [Zero R] [One R] (a j : ℕ) : R := if j=a then 1 else 0

theorem expand {R : Type} [CommRing R] (c : ZMod p → R)
    (f : Net p (Fin (s+1)) (Fin s)) (x : ℕ → R) (i : Fin s) :
    Net.eval c f (pad s x) i =
      ∑ a ∈ Finset.range s, Net.eval c f (pad s (one a)) i * x a := by
  have h : pad s x = fun j => ∑ a : Fin s, x a.val * pad s (one a.val) j := by
    funext j
    by_cases e : j.val < s
    · let a : Fin s := ⟨j.val,e⟩
      rw [Finset.sum_eq_single a]
      · simp [pad,one,a,e]
      · intro b _ hb
        have hne : j.val≠b.val := fun he => hb (Fin.ext he.symm)
        simp [pad,one,hne]
      · simp
    · simp [pad,e]
  rw [h,Net.eval_sum,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intros
  rw [mul_comm]

def flipped (s : ℕ) (a : ℕ) : Fin (len s) := ⟨s-1-a,by have := room s; omega⟩

theorem before_one (s : ℕ) (ξ : ZMod p) (a : ℕ) (ha : a<s) :
    (before s ξ).short (pad s (one a)) =
      fun t => if t=flipped s a then phase ξ⁻¹ a else 0 := by
  funext t
  simp only [before,short,eval,Fin.sum_univ_one,id_eq,pad,one,rev,
    ← Fin.val_inj,flipped]
  by_cases h : t.val=s-1-a
  · simp [h,show s-1-a<s by omega,show s-1-(s-1-a)=a by omega,ha]
  · have he : s-1-t.val≠a ∨ s≤t.val := by omega
    rcases he with e|e
    · simp [e,h]
    · simp [Nat.not_lt.mpr e,h]

theorem plan_one [Fact p.Prime] (hp : p%2=1) (hξ : ξ≠0) (a : ℕ) (ha : a<s) (i : Fin s) :
    (plan s ξ).short (pad s (one a)) i = ξ^(i.val*a) := by
  rw [plan,short_seq,short_seq,before_one _ _ _ ha]
  have ha' : i.val+a < len s := by have := room s; omega
  let j : Fin (len s) := ⟨i.val+a,ha'⟩
  let t := chosen s i
  let k := flipped s a
  have e : k.val+j.val=t.val := by
    change s-1-a+(i.val+a)=i.val+s-1
    omega
  have hm : (kernel p (exponent s) (fixed s ξ)).short
      (fun z => if z=k then phase ξ⁻¹ a else 0) t =
      phase ξ⁻¹ a * phase ξ (i.val+a) := by
    rw [kernel_ok hp,ordinary,Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · rw [ite_eq_left e,ite_eq_left rfl]; rfl
      · intro l _ hl
        have ne : k.val+l.val≠t.val := fun h => hl (Fin.ext (by omega))
        simp [ne]
      · simp
    · intro l _ hl; simp [hl]
    · simp
  change (after s ξ).short _ i = _
  simpa only [after,short,eval,Fin.sum_univ_one,id_eq] using
    ((congrArg (fun z => phase ξ⁻¹ i.val*z) hm).trans (phase_identity hξ i.val a))

theorem plan_short [Fact p.Prime] (hp : p%2=1) (hξ : ξ≠0) (x : ℕ → ZMod p) (i : Fin s) :
    (plan s ξ).short (pad s x) i =
      ∑ a ∈ Finset.range s, ξ^(i.val*a) * x a := by
  rw [short,expand]
  exact Finset.sum_congr rfl fun a ha =>
    congrArg (fun z => z*x a) (plan_one hp hξ a (Finset.mem_range.mp ha) i)

def depth (s : ℕ) := 1024*(s.log2+3)+4
def sizeBound (s : ℕ) := 200000*(s+1)*(s.log2+3)^16

theorem plan_price (s : ℕ) (ξ : ZMod p) : Price (plan s ξ) (sizeBound s) (depth s) := by
  have a : Price (before s ξ) (4*Fintype.card (Fin (len s))) 2 := ⟨le_rfl,le_rfl⟩
  have b : Price (after s ξ) (4*Fintype.card (Fin s)) 2 := ⟨le_rfl,le_rfl⟩
  apply (a.seq ((kernel_price p (exponent s) (fixed s ξ)).seq b)).relax
  · rw [Fintype.card_fin,Fintype.card_fin]
    let m := (s.log2+3)^16
    have h : len s ≤ 4*(s+1) := extent s
    have e : s+1 ≤ (s+1)*m := Nat.le_mul_of_pos_right _ (by unfold m; positivity)
    have hm := Nat.mul_le_mul_right m h
    rw [Nat.mul_assoc 4] at hm
    change 4*len s+(len s*(32768*m)+4*s) ≤ 200000*(s+1)*m
    rw [Nat.mul_left_comm (len s),Nat.mul_assoc 200000]
    omega
  · unfold height depth exponent; omega

end Evidence.Fast
