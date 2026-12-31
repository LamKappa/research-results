import Word3.OrbitBits
import Word3.OrbitHistogram
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Abel

/-! The eight cyclic families. A base unit is 210 million binary places
in the normalization of §3.1. Multiplicity is per *individual* mask.
The gap statistic below is measured in the new frame. -/
set_option autoImplicit false
namespace BOne.Seven
open Word3.Orbit Finset
abbrev S := ZMod 7
abbrev Kind := Fin 8
abbrev Pattern := Kind × S
def bySize {α : Type} (x y z w : α) (a : Kind) : α :=
  ![x,y,y,y,z,z,w,w] a

def rep : Kind → Finset S :=
  ![{0},{0,1},{0,2},{0,3},{0,1,3},{0,1,5},{0,1,2,4},{0,1,2,5}]
def shift (r : S) (a : Finset S) := a.image (fun i => r+i)
def cells (p : Pattern) := shift p.2 (rep p.1)
def per : Kind → ℕ := bySize 955410 1097360 996240 668460
def counts (k : ℕ) (i : Pattern) := per i.1*k
def dist (a b : Kind) (r : S) : ℕ := (rep b \ shift r (rep a)).card
def cross (a b : Pattern) (r : S) : ℕ := dist a.1 b.1 (r + a.2 - b.2)
abbrev width : ℕ := 53038230
abbrev size : ℕ := 132052830
abbrev bits : ℕ := 371267610
abbrev unit : ℕ := 210000000

theorem slots : Fintype.card S = 7 := ZMod.card _
theorem masks : Fintype.card Pattern = 56 := by rw [Fintype.card_prod,slots,Fintype.card_fin]
theorem rep_size (a : Kind) : (rep a).card = bySize 1 2 3 4 a := by
  revert a;decide +kernel

theorem card_shift (r : S) (a : Finset S) : (shift r a).card = a.card :=
  card_image_of_injective _ (add_right_injective r)

theorem mem_shift (r x : S) (a : Finset S) : x ∈ shift r a ↔ x-r ∈ a := by
  rw [shift,mem_image]
  constructor
  · rintro ⟨y,h,rfl⟩
    simpa using h
  · intro h
    exact ⟨x-r,h,by abel⟩

theorem cross_dist (a b : Pattern) (r : S) :
    (cells b \ shift r (cells a)).card = cross a b r := by
  rw [cross,dist]
  conv_rhs => rw [←card_shift b.2]
  congr 1
  ext i
  simp only [cells,mem_sdiff,mem_shift]
  rw [show i-b.2-(r+a.2-b.2) = i-r-a.2 by abel]

theorem num_le (a b : Kind) (r : S) : dist a b r ≤ 4 := by
  apply (card_le_card (sdiff_subset (s:=rep b) (t:=shift r (rep a)))).trans
  revert b;decide +kernel

theorem cross_zero (a : Pattern) : cross a a 0 = 0 := by
  simp [cross,dist,shift]

theorem card_cells (p : Pattern) : (cells p).card = bySize 1 2 3 4 p.1 := by
  rw [cells,card_shift,rep_size]

theorem per_pos (a : Kind) : 0 < per a := by revert a;decide +kernel
theorem count_pos {k : ℕ} (hk : 0 < k) (a : Pattern) : 0 < counts k a :=
  Nat.mul_pos (per_pos a.1) hk

theorem count_sum (k : ℕ) : ∑ i, counts k i = width*k := by
  simp only [counts,← sum_mul]
  exact congrArg (fun n => n*k) (by decide +kernel)

theorem sources (k : ℕ) : ∑ i, counts k i * (cells i).card = size*k := by
  simp_rw [counts,card_cells,mul_right_comm _ k,←sum_mul]
  exact congrArg (fun n => n*k) (by decide +kernel)

theorem integral :
    width * 7 = bits ∧ size * 1000000 = unit * 628823 ∧
    bits * 1000000 = unit * 1767941 ∧
    (bits-size) * 1000000 = unit * 1139118 := by decide

end BOne.Seven
