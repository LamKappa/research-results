import Evidence.FastChirpBase

/-!
Uniform chirp transform and its integer lift. Both runs use the same
finite plan. Tables indexed by Fin and their products or by ZMod h are
ordinary addressed tables. Evaluation is a pass over a layer, with every
row, all fixed-side preprocessing, and all copies charged. The short-work
surcharge covers construction of selectors, binary powering of constants,
inverses on ordinary residues, arithmetic, addressing and loop control.
-/
namespace Evidence.Fast
open Net
variable {p s u i a : ℕ} {ξ : ZMod p}

def slots (s p : ℕ) := s.log2+p.log2+8

def output {R : Type} [Zero R] (s p : ℕ) (z : Trace (Fin s → R)) :
    Trace (ℕ → R) :=
  ⟨fun i => if h : i<s then z.val ⟨i,h⟩ else 0,
   (z.ticks+10*(s+1)+10*len s)*64*(slots s p)^5⟩

def shortRun (s : ℕ) (ξ : ZMod p) (x : ℕ → ZMod p) :=
  output s p ((plan s ξ).evalP (pad s x))

def wideRun (s : ℕ) (ξ : ZMod p) (x : ℕ → ℤ) :=
  output s p ((plan s ξ).evalZ (pad s x))

def chirp (s : ℕ) (ξ : ZMod p) (x : ℕ → ZMod p) := (shortRun s ξ x).val
def lift (s : ℕ) (ξ : ZMod p) (x : ℕ → ℤ) := (wideRun s ξ x).val

theorem chirp_eq [Fact p.Prime] (hp : p%2=1) (hξ : ξ≠0) (x : ℕ → ZMod p)
    (hi : i<s) :
    chirp s ξ x i = ∑ a ∈ Finset.range s, ξ^(i*a) * x a := by
  simp only [chirp,shortRun,output,dite_eq_left hi,(Net.evalP_ok _ _).1]
  exact plan_short hp hξ x ⟨i,hi⟩

theorem lift_mod [NeZero p] (s : ℕ) (ξ : ZMod p) (x : ℕ → ℤ) (i : ℕ) :
    (lift s ξ x i : ZMod p) = chirp s ξ (fun a => (x a : ZMod p)) i := by
  have h : (fun a => (↑(pad s x a : ℤ) : ZMod p)) =
      pad s (fun a => (x a : ZMod p)) := by
    funext a; simp [pad]
  simp only [chirp,lift,shortRun,wideRun,output,(Net.evalP_ok _ _).1,(Net.evalZ_ok _ _).1]
  by_cases hi : i<s
  · rw [dite_eq_left hi,dite_eq_left hi,cast_wide,h]
  · simp [hi]

theorem lift_eq [NeZero p] (ξ : ZMod p) (x : ℕ → ℤ) (hi : i<s) :
    lift s ξ x i = ∑ a ∈ Finset.range s,
      lift s ξ (fun j => if j=a then 1 else 0) i * x a := by
  simp only [lift,wideRun,output,dite_eq_left hi,(Net.evalZ_ok _ _).1]
  exact expand _ (plan s ξ) x ⟨i,hi⟩

theorem lift_entry [Fact p.Prime] (hp : p%2=1) (hξ : ξ≠0) (hi : i<s) (ha : a<s) :
    (lift s ξ (fun j => if j=a then 1 else 0) i : ZMod p) = ξ^(i*a) := by
  rw [lift_mod,chirp_eq hp hξ _ hi]
  simp [mul_ite,Finset.mem_range.mpr ha]

theorem lift_bound [NeZero p] (ξ : ZMod p) (hi : i<s) (a : ℕ) :
    (lift s ξ (fun j => if j=a then 1 else 0) i).natAbs ≤ (2*p)^depth s := by
  let x : ℕ → ℤ := fun j => if j=a then 1 else 0
  have h : ∀ j, (pad s x j).natAbs ≤ 1 := by
    intro j
    unfold pad x
    split
    · split <;> decide
    · decide
  simp only [lift,wideRun,output,dite_eq_left hi,(Net.evalZ_ok _ _).1]
  apply (wide_le (plan s ξ) (pad s x) 1 h ⟨i,hi⟩).trans
  rw [mul_one]
  exact Nat.pow_le_pow_right (by have := NeZero.pos p; omega) (plan_price s ξ).2

def fee (s p : ℕ) := 10000*sizeBound s*(slots s p)^6

theorem charge {R : Type} [Zero R] {z : Trace (Fin s → R)}
    (hc : z.ticks ≤ sizeBound s * units p) :
    (output s p z).ticks ≤ fee s p := by
  have hu : units p ≤ 16*slots s p := by unfold units slots; omega
  have h : s+1 ≤ sizeBound s := by
    apply Nat.le_trans (show s+1 ≤ 200000*(s+1) by omega)
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hl : s+1 ≤ sizeBound s * slots s p :=
    h.trans (Nat.le_mul_of_pos_right _ (by unfold slots; omega))
  have hs : z.ticks ≤ 16*(sizeBound s * slots s p) := by
    apply (hc.trans (Nat.mul_le_mul_left _ hu)).trans
    exact le_of_eq (by ring)
  have he := extent s
  have h' : (z.ticks+10*(s+1)+10*len s)*64 ≤ 10000*(sizeBound s*slots s p) := by omega
  calc
    _ ≤ 10000*(sizeBound s*slots s p)*(slots s p)^5 := Nat.mul_le_mul_right _ h'
    _ = fee s p := by unfold fee; ring

theorem short_ticks (s : ℕ) (ξ : ZMod p) (x : ℕ → ZMod p) :
    (shortRun s ξ x).ticks ≤ fee s p := by
  apply charge
  rw [(Net.evalP_ok _ _).2]
  exact Nat.mul_le_mul_right _ (plan_price s ξ).1

theorem wide_ticks [NeZero p] (s : ℕ) (ξ : ZMod p) (x : ℕ → ℤ) :
    (wideRun s ξ x).ticks ≤ fee s p := by
  apply charge
  rw [(Net.evalZ_ok _ _).2]
  exact Nat.mul_le_mul_right _ (plan_price s ξ).1

theorem log_le {n : ℕ} (h : n ≤ 2^u) : n.log2 ≤ u := by
  by_cases e : n=0
  · simp [e]
  exact Nat.le_of_lt_succ ((Nat.log2_lt e).mpr
    (h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

theorem depth_le (hs : s ≤ 2^u) : depth s ≤ 1024*(u+3)+4 := by
  have := log_le hs
  unfold depth
  omega

theorem fee_le (hs : s ≤ 2^u) (hp : p ≤ 2^u) :
    fee s p ≤ 10^15*(s+1)*(u+5)^22 := by
  have h : s.log2+3 ≤ u+5 := by have := log_le hs; omega
  have h' : slots s p ≤ 2*(u+5) := by
    have := log_le hs
    have := log_le hp
    unfold slots; omega
  unfold fee sizeBound
  calc
    _ ≤ 10000*(200000*(s+1)*(u+5)^16)*(2*(u+5))^6 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))) (Nat.pow_le_pow_left h' _)
    _ = 128000000000*(s+1)*(u+5)^22 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end Evidence.Fast
