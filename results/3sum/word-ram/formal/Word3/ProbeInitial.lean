import Word3.ProbeEvents

/-!
The initial (33) count is proved by retaining every dictionary return.
In a single pass the compatibility saving is canceled by the cost of
the free-bit tickets, with no restriction on the number of true triples.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe
open Orbit Orbit.Shifts Finset
open scoped Classical

variable {α G T H A J I Y : Type} {k d j : ℕ}
  [Fintype G] [DecidableEq G]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  [Fintype I] [DecidableEq I] [AddCommGroup Y] [DecidableEq Y]
  (b : Block G T H (A × J) A k) (ids : I → Fin b.batches)
  (R : Rows I (ell p d) k) (g : Name p d) (t : I → Tag k)
  (L : Lanes α (Direct p d) (Hi I H A) (Band I T J) Y)
  (τ : Origin d)

open Phys

theorem crossing_source (s v : Layout G k) (r : G → Slot) :
    Orbit.J s v r ≤ 313664*k := by
  rw [← crossing_eq]
  exact (card_le_card sdiff_subset).trans_eq (source_count _)

omit [DecidableEq I] [Fact p.Prime] in
theorem batch_crossing (D : Design G k) (R : Rows I (ell p d) k) (t : I → Tag k) :
    totalCount D R g t ≤ 313664*k*Fintype.card I := by
  unfold totalCount localCount
  refine (sum_le_card_nsmul _ _ _ (fun i _ => crossing_source (D.2 (t i)) (D.2 (t i+(action R g i).2)) (displacement D (action R g i).1))).trans_eq ?_
  rw [card_univ,smul_eq_mul,mul_comm]

omit [DecidableEq I] [DecidableEq G] [Fact p.Prime] in
theorem batch_crossing_max (D : Design G k) (R : Rows I (ell p d) k) (t : I → Tag k) :
    totalCount D R g t ≤ 4*Fintype.card G*Fintype.card I := by
  unfold totalCount
  exact (sum_le_card_nsmul _ _ _ (fun i _ => count_le D (action R g i) (t i))).trans_eq
    (by rw [card_univ,smul_eq_mul,mul_comm])

omit [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T] [AddCommGroup T]
    [AddCommGroup J] [AddCommGroup H] [AddCommGroup A] [Module (ZMod p) H] [Module (ZMod p) A]
    [Module (ZMod p) J] [AddCommGroup Y] [DecidableEq Y] [Fact p.Prime] in
theorem tickets_max :
    (tickets (U:=FreeStrings b.design R g t) L g).card ≤
      L.left.card * 2^(ell p d + 313664*k*Fintype.card I) := by
  rw [ticket_rows,free_count,mul_assoc,←pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add (weight_le _) (batch_crossing g b.design R t)))

variable [Fintype T] [Fintype H] [Fintype A] [Fintype J]

def unitBound (p d : ℕ) (G I T J : Type) [Fintype G] [Fintype I] [DecidableEq I]
    [Fintype T] [Fintype J] [NeZero p] (B : ℕ) :=
  Fintype.card (Direct p d) * 2^ell p d * 2^(4*Fintype.card G*Fintype.card I) *
    Fintype.card (Band I T J) * B^3

def initial (p d : ℕ) [NeZero p] (b : Block G T H (A × J) A k) (I : Type) [Fintype I]
    [DecidableEq I] (B : ℕ) := Fintype.card (Pass b I d) * unitBound p d G I T J B

variable {B : ℕ}
theorem pass_bound (hx : Caps L.left L.x B) (hy : Caps L.right L.y B) (hz : Caps L.target L.z B)
    (s : Pass b I d) : (passEvents b R g L s).card ≤ unitBound p d G I T J B := by
  let V := adapter p b s.2.1 R g s.2.2
  have h1 := admissible_count p b s.2.1 R g s.2.2
  have he : (admissible V).card * Fintype.card (FreeStrings b.design R g s.2.2) ≤
      2^(4*Fintype.card G*Fintype.card I) := by
    rw [free_count]
    exact (Nat.mul_le_mul_right _ h1).trans_eq (by rw [←pow_add,
      Nat.sub_add_cancel (batch_crossing_max g b.design R s.2.2)])
  exact (batch_return_count L V s.1 g hx hy hz).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)))

theorem byLevel_bound (hx : Caps L.left L.x B) (hy : Caps L.right L.y B) (hz : Caps L.target L.z B)
    (hj : j ≤ ell p d) : (byLevel b R L hj).card ≤ initial p d b I B * 2^j := by
  simp only [byLevel,card_sigma]
  have hs (g : Name p d) (_ : g ∈ moves hj) :
      (∑ s, (passEvents b R g L s).card) ≤ initial p d b I B := by
    refine (sum_le_card_nsmul _ _ _ (fun s _ => pass_bound b R g L hx hy hz s)).trans_eq ?_
    rw [smul_eq_mul,card_univ]
    rfl
  refine (sum_le_card_nsmul _ _ _ hs).trans ?_
  rw [smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (by have h := moves_count hj; omega)

variable [DecidableEq α]
   (r : Codec (Direct p d × Phys.Inter I G))
   (l : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) Y))


theorem W_initial (hx : Caps L.left L.x B) (hy : Caps L.right L.y B) (hz : Caps L.target L.z B)
    (hj : j ≤ ell p d) : W b R L r l hj ≤ initial p d b I B * 2^j := by
  rw [W_exact]
  exact byLevel_bound b R L hx hy hz hj

end Word3.Probe
