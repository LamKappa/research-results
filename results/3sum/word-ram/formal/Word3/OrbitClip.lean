import Word3.OrbitFree

/-!
A physical word has four bits per group. Clipping the complementary side
to zero lets both the row and source be sampled uniformly using the same
word type. The score upper-bounds 800 times the base-two logarithm of the
weight-class multiplicity.
-/
set_option autoImplicit false
namespace Word3.Orbit
open Finset

def sideMask (src : Bool) (a : Mask) := if src then cells a else (cells a)ᶜ

def width (src : Bool) (a : Mask) := (sideMask src a).card

def clip (src : Bool) (a : Mask) (w : Nibble) : Nibble :=
  fun i => if i ∈ sideMask src a then w i else false

def wt (w : Nibble) : ℕ := (univ.filter (fun i => w i = true)).card

def singleWeight (src : Bool) (a : Mask) (w : Nibble) := wt (clip src a w)

def mergeCell (a : Mask) (x y : Nibble) : Nibble :=
  fun i => if i ∈ cells a then y i else x i

theorem wt_le (w : Nibble) : wt w ≤ 4 := (card_le_univ _).trans_eq card_slot

theorem wt_sum (a : Mask) (w : Nibble) :
    singleWeight false a w + singleWeight true a w = wt w := by
  revert a w
  decide +kernel

theorem wt_move (w : Nibble) (r : Slot) : wt (fun i => w (r+i)) = wt w := by
  revert w r
  decide +kernel

theorem width_formula (src : Bool) (a : Mask) :
    width src a = (if src then bySize 1 2 3 a else bySize 3 2 1 a) := by
  revert src a
  decide +kernel

def mult (src : Bool) (a : Mask) (w : Nibble) : ℕ :=
  let l := width src a
  let h := singleWeight src a w
  if h = 0 ∨ h = l then 1 else l

def score (src : Bool) (a : Mask) (w : Nibble) : ℕ :=
  if mult src a w = 2 then 800 else if mult src a w = 3 then 1268 else 0

def meanScore (src : Bool) (a : Mask) : ℕ :=
  if src then bySize 0 400 951 a else bySize 951 400 0 a

theorem score_average (src : Bool) (a : Mask) :
    (∑ w : Nibble, score src a w) = 16 * meanScore src a := by
  revert src a
  decide +kernel

theorem score_range (src : Bool) (a : Mask) (w : Nibble) :
    score src a w ≤ 1268 ∧ meanScore src a ≤ 1268 := by
  revert src a w
  decide +kernel

theorem score_bound (src : Bool) (a : Mask) (w : Nibble) :
    mult src a w ^ 800 ≤ 2 ^ score src a w := by
  revert src a w
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem same_bits_count (src : Bool) (a : Mask) (w : Nibble) :
    (univ.filter (fun v : Nibble => clip src a v = clip src a w)).card *
      2^width src a = 16 := by
  revert src a w
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem same_weight_count (src : Bool) (a : Mask) (w : Nibble) :
    (univ.filter (fun v : Nibble => singleWeight src a v = singleWeight src a w)).card *
      2^width src a = 16 * mult src a w := by
  revert src a w
  decide +kernel

def sideBits (src : Bool) (k : ℕ) := if src then 313664*k else 456864*k

variable {G : Type*} [Fintype G] {k : ℕ}

def side (src : Bool) (s : Layout G k) (w : Word G) : Word G :=
  fun g => clip src (s.val g) (w g)

def groupWt (w : Word G) : G → ℕ := fun g => wt (w g)

def pack (s : Layout G k) (x y : Word G) : Word G :=
  fun g => mergeCell (s.val g) (x g) (y g)

theorem pack_side_row (s : Layout G k) (x y : Word G) : side false s (pack s x y) = side false s x := by
  funext g i
  by_cases h : i ∈ cells (s.val g) <;> simp [side,clip,pack,sideMask,mergeCell,h]

theorem pack_side_source (s : Layout G k) (x y : Word G) : side true s (pack s x y) = side true s y := by
  funext g i
  by_cases h : i ∈ cells (s.val g) <;> simp [side,clip,pack,sideMask,mergeCell,h]

omit [Fintype G] in
theorem wt_preserved (r : G → Slot) (w : Word G) : groupWt (translate r w) = groupWt w :=
  funext fun g => wt_move (w g) (r g)

theorem side_width (src : Bool) (s : Layout G k) : ∑ g, width src (s.val g) = sideBits src k := by
  rw [hist_weight s.val (width src),s.property]
  cases src
  · have he : (fun i => counts k i * width false i) =
        bySize (31853*k*3) (1568*k*2) (13953*k*1) := by
      funext i
      rw [width_formula]
      rcases i with _|(_|_) <;> rfl
    rw [he,sum_bySize]
    simp only [sideBits,Bool.false_eq_true,ite_false]
    ring
  · have he : (fun i => counts k i * width true i) =
        bySize (31853*k*1) (1568*k*2) (13953*k*3) := by
      funext i
      rw [width_formula]
      rcases i with _|(_|_) <;> rfl
    rw [he,sum_bySize]
    simp only [sideBits,ite_true]
    ring

theorem score_margin (src : Bool) (s : Layout G k) :
    (∑ g, meanScore src (s.val g)) + 40000*k + 800*(242560*k) ≤ 800*sideBits src k := by
  rw [hist_weight s.val (meanScore src),s.property]
  cases src
  · have he : (fun i => counts k i * meanScore false i) =
        bySize (31853*k*951) (1568*k*400) (13953*k*0) := by
      funext i
      rcases i with _|(_|_) <;> rfl
    rw [he,sum_bySize]
    simp only [sideBits,Bool.false_eq_true,ite_false]
    omega
  · have he : (fun i => counts k i * meanScore true i) =
        bySize (31853*k*0) (1568*k*400) (13953*k*951) := by
      funext i
      rcases i with _|(_|_) <;> rfl
    rw [he,sum_bySize]
    simp only [sideBits,ite_true]
    omega

def typical (src : Bool) (s : Layout G k) (w : Word G) : Prop :=
  (∑ g, score src (s.val g) (w g)) + 800*(242560*k) ≤ 800*sideBits src k

end Word3.Orbit
