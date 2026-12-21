import Word3.ProbeInitial

/-! Finite forms of (29)–(32) for the exact layouts and selected matrix.
The sum uses labels of receiving rows. Source or target weights have
no role in any of the upper bounds. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {α G T H A J I Y : Type} {k d j : ℕ}
  [Fintype G] [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  [Fintype I] [DecidableEq I] [AddCommGroup Y] [DecidableEq Y]
  (b : Block G T H (A × J) A k) (ids : I → Fin b.batches)
  (R : Rows I (ell p d) k) (g : Name p d) (t : I → Tag k)
  (L : Lanes α (Direct p d) (Hi I H A) (Band I T J) Y)
  (τ : Origin d)

open Phys
open scoped BigOperators

def matchBudget (p d : ℕ) (G I T J : Type) [Fintype G] [Fintype I] [DecidableEq I]
    [Fintype T] [Fintype J] [NeZero p] (B : ℕ) :=
  Fintype.card (Direct p d) * 2^ell p d * 2^(4*Fintype.card G*Fintype.card I) *
    Fintype.card (Band I T J) * (B*B)

variable {B : ℕ}

def matchRows (s : Pass b I d) :=
  (hits L (adapter p b s.2.1 R g s.2.2) s.1 g).card

def copies (s : Pass b I d) :=
  (tickets (U:=FreeStrings b.design R g s.2.2) L g).card

def allMatches (hj : j ≤ ell p d) := ∑ v ∈ moves hj, ∑ s, matchRows b R v L s
def allCopies (hj : j ≤ ell p d) := ∑ v ∈ moves hj, ∑ s, copies b R v L s

omit [DecidableEq Y] [AddCommGroup Y] in
theorem bound29 (hy : Caps L.right L.y B) (hz : Caps L.target L.z B) (s : Pass b I d) :
    matchRows b R g L s * 2^Shifts.weight g * 2^totalCount b.design R g s.2.2 ≤
      matchBudget p d G I T J B := by
  have hh := hit_count L (adapter p b s.2.1 R g s.2.2) s.1 g hy hz
  have he := admissible_count p b s.2.1 R g s.2.2
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)).trans ?_
  have h1 : (2:ℕ)^ell p d = 2^(ell p d-Shifts.weight g) * 2^Shifts.weight g := by
    rw [←pow_add,Nat.sub_add_cancel (Shifts.weight_le _)]
  have h2 : (2:ℕ)^(4*Fintype.card G*Fintype.card I) =
      2^(4*Fintype.card G*Fintype.card I-totalCount b.design R g s.2.2) *
        2^totalCount b.design R g s.2.2 := by
    rw [←pow_add,Nat.sub_add_cancel (batch_crossing_max g b.design R s.2.2)]
  unfold matchBudget
  rw [h1,h2]
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ he))))).trans_eq ?_
  ring

omit [DecidableEq Y] [AddCommGroup Y] in
theorem matches_real (hy : Caps L.right L.y B) (hz : Caps L.target L.z B) (s : Pass b I d) :
    (matchRows b R g L s:ℝ) ≤ (matchBudget p d G I T J B:ℝ) *
      ((1/2:ℝ)^Shifts.weight g * (1/2:ℝ)^totalCount b.design R g s.2.2) := by
  rw [div_pow,div_pow,one_pow,one_pow,div_mul_div_comm,one_mul,←mul_div_assoc,mul_one,
    le_div_iff₀ (by positivity),←mul_assoc]
  exact_mod_cast bound29 b R g L hy hz s

section
variable {M : Type} [Fintype M]
private theorem sum_snd (P Q : Type) [Fintype P] [Fintype Q] (f : M → ℝ) :
    (∑ s : P × Q × M, f s.2.2) = Fintype.card (P × Q × M) * 𝔼 t, f t := by
  rw [Fintype.card_prod,Fintype.card_prod]
  push_cast
  rw [mul_assoc, mul_assoc (Fintype.card Q:ℝ),Fintype.card_mul_expect]
  simp only [Fintype.sum_prod_type,sum_const,nsmul_eq_mul,card_univ]
end

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq G] [DecidableEq H]
    [DecidableEq A] [DecidableEq J] [DecidableEq T] [AddCommGroup T] [AddCommGroup J]
    [AddCommGroup H] [AddCommGroup A] [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A]
    [Module (ZMod p) J] in
theorem sum_charges (hj : j ≤ ell p d) (a : ℝ) :
    (∑ v ∈ moves hj, ∑ s : Pass b I d, a^Shifts.weight v * a^totalCount b.design R v s.2.2) =
    Fintype.card (Pass b I d) * charge b.design R a (moves hj) := by
  rw [charge,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [sum_snd (Origin d) (I → Fin b.batches)
    (fun t : I → Tag k => a^Shifts.weight v * a^totalCount b.design R v t),←mul_expect]

omit [DecidableEq Y] [AddCommGroup Y] in
theorem bound30 (hy : Caps L.right L.y B) (hz : Caps L.target L.z B) (hj : j ≤ ell p d) :
    (allMatches b R L hj:ℝ) ≤ (matchBudget p d G I T J B:ℝ) *
      (Fintype.card (Pass b I d) * charge b.design R (1/2) (moves hj)) := by
  rw [←sum_charges,allMatches,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro v _
  rw [Nat.cast_sum,mul_sum]
  exact sum_le_sum fun s _ => matches_real b R v L hy hz s

omit [Fintype T] [Fintype H] [Fintype A] [Fintype J] [DecidableEq H]
    [DecidableEq A] [DecidableEq J] [DecidableEq T] [AddCommGroup T] [AddCommGroup J]
    [AddCommGroup H] [AddCommGroup A] [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A]
    [Module (ZMod p) J] [AddCommGroup Y] [DecidableEq Y] in
theorem bound32 (hj : j ≤ ell p d) : (allCopies b R L hj:ℝ) = (L.left.card:ℝ) *
      (Fintype.card (Pass b I d) * charge b.design R 2 (moves hj)) := by
  rw [←sum_charges,allCopies,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [copies,ticket_rows,free_count]
  push_cast
  ring

end Word3.Probe
