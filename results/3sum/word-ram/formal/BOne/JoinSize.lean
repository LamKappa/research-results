import BOne.KeyCap

/-! Explicit per-tag scratch bound for the two directories and
their input records, including the binary prefix index. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)

omit hp in
theorem extra_small {k : ℕ} (h : 100 ≤ k) : 128*(keyBits*k+1) ≤ 2^k := by
  induction k, h using Nat.le_induction with
  | base => decide
  | succ i h ih =>
    rw [pow_succ]
    unfold keyBits at *
    omega

omit hp in
theorem depth_bound (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : 0 < n) :
    128*(depth p m n+1) ≤ level p m n :=
  extra_small ((le_trans (by decide : 100 ≤ 400000000) big).trans
    ((Nat.le_mul_of_pos_left _ hm).trans (Nat.le_mul_of_pos_right _ hn)))

omit hp in
theorem two_maps {z N d : ℕ} (a : N ≤ z^memBits) (w : 128*(d+1) ≤ z) :
    2*Dict.size (N*(d+1)) (4*d) ≤ z^(memBits+2) := by
  have hz : 0 < z := by omega
  have sub : N*(d+1) ≤ z^(memBits+1) :=
    (Nat.mul_le_mul a (by omega : d+1 ≤ z)).trans_eq (pow_succ ..).symm
  have sp : 0 < z^(memBits+1) := Nat.pow_pos hz
  have p : 2*Dict.size (N*(d+1)) (4*d) = 46+(4+24*d)*(N*(d+1)) := by
    unfold Dict.size Trie.Batch.span Trie.past Trie.edge Dict.head
    ring
  rw [p,show memBits+2=memBits+1+1 by rfl,pow_succ' _ (memBits+1)]
  have u := Nat.mul_le_mul_right (z^(memBits+1)) (by omega : 46+(4+24*d) ≤ z)
  rw [Nat.add_mul] at u
  have b := Nat.mul_le_mul_left (4+24*d) sub
  omega

variable {X Y : Type} {B : Context X} {G : Context Y} {π : Y → X} {s : X → ℕ}
    {D : (x : X) → Seven.Data p m (s x)} {P : (x : X) → Certificate.Dye p m (s x)}
    {d : (x : X) → ShiftWord p m J (s x)} {t : (x : X) → Tag p m (s x)}

def count (T : Certificate p m J b)
    (d : (x : X) → ShiftWord p m J (s x)) (t : (x : X) → Tag p m (s x)) (x : X) :=
  length T (d x) (t x)

def cells (p m : ℕ) (s : X → ℕ) (x : X) := level p m (s x) ^ (memBits+2)

theorem fits_both (big : 400000000 ≤ digits p) (hm : 0 < m)
    (hn : ∀ x, 0 < s x) (x : X) :
    Interval.space (count T d t) (fun x => depth p m (s x)) x ≤ cells p m s x :=
  two_maps (length_cap T (d x) (t x)) (depth_bound big hm (hn x))

end BOne.Join
