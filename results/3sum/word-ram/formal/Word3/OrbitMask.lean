import Word3.OrbitBits
import Word3.OrbitHistogram
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation

/-!
We prescribe the multiplicity of each of the fourteen nonempty proper
subsets of the four positions. With M = 640000 k all these counts are
integers. Conditioning on the exact fourteen counts entails only a
polynomial factor in the number of groups.
-/
set_option autoImplicit false
namespace Word3.Orbit
open Finset

abbrev Slot := ZMod 2 × ZMod 2
abbrev Mask := Slot ⊕ Fin 6 ⊕ Slot

def cells : Mask → Finset Slot
  | .inl s => {s}
  | .inr (.inl i) =>
    ![{(0,0),(0,1)},{(0,0),(1,0)},{(0,0),(1,1)},
      {(0,1),(1,0)},{(0,1),(1,1)},{(1,0),(1,1)}] i
  | .inr (.inr s) => {s}ᶜ

def bySize {α : Type*} (a b c : α) : Mask → α
  | .inl _ => a
  | .inr (.inl _) => b
  | .inr (.inr _) => c

def perMask : Mask → ℕ := bySize 31853 1568 13953

def counts (k : ℕ) (a : Mask) : ℕ := perMask a * k

abbrev Layout (G : Type*) [Fintype G] (k : ℕ) := Assignments G (counts k)

theorem card_slot : Fintype.card Slot = 4 := by decide +kernel

theorem card_mask : Fintype.card Mask = 14 := by decide +kernel

theorem slot_self (s : Slot) : s+s=0 := by revert s; decide +kernel

theorem mask_size (a : Mask) : (cells a).card = bySize 1 2 3 a := by
  revert a
  decide +kernel

theorem mask_bounds (a : Mask) : 1 ≤ (cells a).card ∧ (cells a).card ≤ 3 := by
  rw [mask_size]
  rcases a with _|(_|_) <;> norm_num [bySize]

theorem count_pos {k : ℕ} (hk : 0 < k) (a : Mask) : 0 < counts k a := by
  apply Nat.mul_pos _ hk
  rcases a with _|(_|_) <;> norm_num [perMask,bySize]

theorem sum_bySize (a b c : ℕ) :
    (∑ i : Mask, bySize a b c i) = 4*a + 6*b + 4*c := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [bySize,sum_const,card_univ,card_slot,Fintype.card_fin,smul_eq_mul]
  ring

theorem counts_sum (k : ℕ) : ∑ a : Mask, counts k a = 192632*k := by
  unfold counts perMask
  rw [← sum_mul,sum_bySize]

theorem prod_counts {M : Type*} [CommMonoid M] (a b c : M) (k : ℕ) :
    (∏ i, (bySize a b c i)^counts k i) =
      a ^ (127412*k) * b ^ (9408*k) * c ^ (55812*k) := by
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [counts,perMask,bySize,prod_const,card_univ,card_slot,Fintype.card_fin,
    ← pow_mul, mul_assoc]
  rw [show 31853*(k*4) = 127412*k by ring,show 1568*(k*6) = 9408*k by ring,
    show 13953*(k*4) = 55812*k by ring]

def shift (r : Slot) (s : Finset Slot) := s.image (fun u => r+u)

theorem shift_card (r : Slot) (s : Finset Slot) : (shift r s).card = s.card :=
  card_image_of_injective _ (add_right_injective r)

def cross (a b : Mask) (r : Slot) : ℕ := crossing (shift r (cells a)) (cells b)

theorem cross_le (a b : Mask) (r : Slot) : cross a b r ≤ 3 :=
  (card_le_card sdiff_subset).trans (mask_bounds b).2

theorem cross_identity (a : Mask) : cross a a 0 = 0 := by
  simp [cross, crossing, shift]

variable {G : Type*} [Fintype G] [DecidableEq G] {k : ℕ}

def positions (f : G → Finset Slot) := univ.filter (fun p : G × Slot => p.2 ∈ f p.1)

def source (s : Layout G k) := positions (cells ∘ s.val)

def moved (s : Layout G k) (r : G → Slot) :=
  positions (fun g => shift (r g) (cells (s.val g)))

omit [DecidableEq G] in
theorem positions_count (f : G → Finset Slot) :
    (positions f).card = ∑ g, (f g).card := by
  unfold positions
  rw [card_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  rw [← card_filter]
  simp

omit [DecidableEq G] in
theorem source_count (s : Layout G k) : (source s).card = 313664*k := by
  rw [source, positions_count]
  change (∑ g, (cells (s.val g)).card) = _
  rw [hist_weight s.val (fun a => (cells a).card),s.property]
  have he : (fun i => counts k i * (cells i).card) =
      bySize (31853*k*1) (1568*k*2) (13953*k*3) := by
    funext i
    rw [mask_size]
    rcases i with _|(_|_) <;> rfl
  rw [he,sum_bySize]
  ring

omit [DecidableEq G] in
theorem moved_count (s : Layout G k) (r : G → Slot) : (moved s r).card = 313664*k := by
  rw [← source_count s, moved,source,positions_count,positions_count]
  simp only [shift_card,Function.comp_apply]

def J (s t : Layout G k) (r : G → Slot) := ∑ g, cross (s.val g) (t.val g) (r g)

theorem crossing_eq (s t : Layout G k) (r : G → Slot) :
    crossing (moved s r) (source t) = J s t r := by
  let f (g : G) := cells (t.val g) \ shift (r g) (cells (s.val g))
  have hh : source t \ moved s r = positions f := by
    ext p
    simp [source,moved,positions,f]
  rw [crossing,hh,positions_count]
  rfl

theorem compatible_count (s t : Layout G k) (r : G → Slot) :
    Fintype.card (Pair (moved s r) (source t)) = 2 ^ (4*Fintype.card G - J s t r) := by
  rw [compatible_pair_count ((moved_count s r).trans (source_count t).symm),
    crossing_eq, Fintype.card_prod,card_slot,Nat.mul_comm]

theorem extensions_count (s t : Layout G k) (r : G → Slot)
    (ab : Pair (moved s r) (source t)) :
    Fintype.card {w : G × Slot → Bool // observe (moved s r) (source t) w = ab} = 2 ^ J s t r := by
  rw [completion_count ((moved_count s r).trans (source_count t).symm),crossing_eq]

end Word3.Orbit
