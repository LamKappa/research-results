import BOne.OuterSize

/-! The single execution pays for the program, all padding, input
and output, the initial workspace and every actual instruction. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 2100000
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
namespace Outer
variable (A : Child κ w) (short : Bool)

def effort (K e : ℕ) :=
  (A.cost+1)*Budget.fee K e + 16*coefficient A K + 300

private theorem fixed_charge {l u z n c a : ℕ}
    (h : l ≤ c*z+17) (q : u ≤ a*z) (low : n+4 ≤ z) :
    Word3.total n u l ≤ (c+16*a+300)*z := by
  unfold Word3.total inputWords
  rw [Nat.add_mul,Nat.add_mul c,Nat.mul_assoc 16]
  omega

theorem work_bound (x : V κ w) (e : ℕ) {l : ℕ}
    (h : l ≤ charge (x.n+x.K) (A.time x.n) e + 17) :
    Word3.total x.n (space A x) l ≤ effort A x.K e * Budget.size x.n^(Budget.time+1) := by
  have v := space_paid A x
  rw [A.time_eq] at h
  have b := Budget.charged x.n x.K e A.cost
  have g := Nat.pow_le_pow_right (Nat.zero_lt_of_lt (Budget.two x.n))
    (by decide : Budget.space ≤ Budget.time+1)
  exact fixed_charge (h.trans (Nat.add_le_add_right b 17))
    (v.trans (Nat.mul_le_mul_left _ g)) ((Budget.active x.n).trans g)

def receipt (K e : ℕ) :=
  effort A K e^10000*(2^Budget.unit*4)^18158 +
    coefficient A K^100000*(2^Budget.unit*4)^162883 + 1

theorem prices (x : V κ w) (e : ℕ) {l : ℕ}
    (h : l ≤ charge (x.n+x.K) (A.time x.n) e + 17) :
    Word3.total x.n (space A x) l ^ 10000 ≤ receipt A x.K e * (x.n+2)^18158 ∧
    space A x^100000 ≤ receipt A x.K e * (x.n+2)^162883 := by
  have t := Budget.normalize (r:=10000) (i:=18158) (work_bound A x e h) (by decide)
  have s := Budget.normalize (r:=100000) (i:=162883) (space_paid A x) (by decide)
  exact ⟨t.trans (Nat.mul_le_mul_right _
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..))),
    s.trans (Nat.mul_le_mul_right _ ((Nat.le_add_left ..).trans (Nat.le_add_right ..)))⟩

end Outer
end BOne.Single
