import Word3.OrbitOccupancy
import Word3.OrbitCover
import Mathlib.Data.Nat.Log

/-!
Exact one-block existence theorem for M = 640000 k. The vector spaces are
rounded separately using the smallest coordinate counts with enough
elements. All rates are stated as integer powers or as finite rational
products. No asymptotic rank assumption is needed in this file.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 768
namespace Word3.Orbit
open Finset
open scoped Classical BigOperators

structure Sizes (p k : ℕ) (T H A B : Type*) [Fintype T] [Fintype H] [Fintype A] [Fintype B] : Prop where
  tag : 2^(39328*k) ≤ Fintype.card T
  tag' : Fintype.card T ≤ p * 2^(39328*k)
  head : 2^(242560*k) ≤ Fintype.card H
  head' : Fintype.card H ≤ p * 2^(242560*k)
  row : 2^(214304*k) ≤ Fintype.card A
  row' : Fintype.card A ≤ p^2 * 2^(214304*k)
  src : 2^(71104*k) ≤ Fintype.card B
  src' : Fintype.card B ≤ p * 2^(71104*k)

def factor (p : ℕ) : ℕ := 2560000 * p^6
def coverLog (p k : ℕ) : ℕ := 809856*k + Nat.clog 2 (p^6) + 1
def repMax (p k : ℕ) : ℕ := 5120000 * p^4 * 2^(397408*k)

structure Block (G T H A B : Type*) [Fintype G] (k : ℕ) where
  design : Design G k
  tag : Tag k ↪ T
  common : G → H
  row : G × Slot → A
  src : G × Slot → B
  batches : ℕ
  offset : Fin batches → Numeric T H A B

variable {G T H A B : Type*} [Fintype G] [Fintype T] [Fintype H] [Fintype A] [Fintype B]
variable {p k : ℕ}

theorem Sizes.upper (hs : Sizes p k T H A B) :
    Fintype.card (Numeric T H A B) ≤ p^6 * 2^(809856*k) := by
  simp only [Numeric,Values,Fintype.card_prod]
  refine (Nat.mul_le_mul hs.tag' (Nat.mul_le_mul (Nat.mul_le_mul hs.head' hs.row')
    (Nat.mul_le_mul hs.head' hs.src'))).trans_eq ?_
  rw [show 809856*k=39328*k+((242560*k+214304*k)+(242560*k+71104*k)) by ring]
  simp only [pow_add]
  ring

theorem Sizes.strict (hs : Sizes p k T H A B) :
    Fintype.card (Numeric T H A B) < 2^coverLog p k := by
  apply hs.upper.trans_lt
  unfold coverLog
  rw [pow_succ (2:ℕ) (809856*k + Nat.clog 2 (p^6)),pow_add,mul_comm (p^6)]
  have h := Nat.mul_le_mul_left (2^(809856*k)) (Nat.le_pow_clog (by decide : 1 < 2) (p^6))
  exact h.trans_lt (by
    have hpos : 0 < 2^(809856*k) * 2^Nat.clog 2 (p^6) := by positivity
    omega)

theorem Sizes.capacity_bound (hs : Sizes p k T H A B) :
    capacity H A B ≤ repMax p k * 2^(130560*k) := by
  simp only [capacity,Fintype.card_prod]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul hs.row'
    (Nat.mul_le_mul hs.head' hs.src'))).trans_eq ?_
  unfold repMax
  rw [mul_assoc (5120000*p^4),←pow_add,
    show 397408*k+130560*k = 214304*k+(242560*k+71104*k) by ring]
  simp only [pow_add]
  ring

variable [DecidableEq G] [DecidableEq T] [DecidableEq H] [DecidableEq A] [DecidableEq B]
variable [AddCommGroup T] [AddCommGroup H] [AddCommGroup A] [AddCommGroup B]
variable [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) B]

def Block.anchorSet (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) B] (b : Block G T H A B k) :=
  anchors p b.common b.row b.src b.design b.tag

structure Certified (p : ℕ) [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A]
    [Module (ZMod p) B] (b : Block G T H A B k) : Prop where
  groups : Fintype.card G = 192632*k
  sizes : Sizes p k T H A B
  design : GoodDesign b.design
  density : Fintype.card (Numeric T H A B) ≤ factor p * (b.anchorSet p).card
  reps_bound : ∀ a, (reps p b.common b.design.1 (capacity H A B) a).card ≤ repMax p k
  batch_bound : b.batches ≤ factor p * coverLog p k
  first : ∀ x, ∃! i, Cover.First (b.anchorSet p) b.offset x i

theorem choose_block (hp : 4 < p) (hk : 512 ≤ k) (hN : Fintype.card G = 192632*k)
    (hs : Sizes p k T H A B) : ∃ b : Block G T H A B k, Certified p b := by
  let _ : Nonempty G := Fintype.card_pos_iff.mp (by omega)
  have ha : 2^sideBits false k ≤ 2^(242560*k) * Fintype.card A := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ hs.row)
    rw [←pow_add,show sideBits false k = 242560*k + 214304*k by
      simp only [sideBits,Bool.false_eq_true,ite_false]; ring]
  have hb : 2^sideBits true k ≤ 2^(242560*k) * Fintype.card B := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ hs.src)
    rw [←pow_add,show sideBits true k = 242560*k + 71104*k by
      simp only [sideBits,ite_true]; ring]
  obtain ⟨D,hd⟩ := choose_design (by omega) hN
  obtain ⟨P,R,U,hc⟩ := choose_maps p hp D hs.head ha hb
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Tag k) ≤ Fintype.card T from (binary_card _).le.trans hs.tag)
  have hl := anchors_lower p P R U D hd tag hk hN hc
  have hbound : Fintype.card (Numeric T H A B) ≤ factor p * (anchors p P R U D tag).card := by
    refine hs.upper.trans ((Nat.mul_le_mul_left _ hl).trans_eq ?_)
    unfold factor
    ring
  obtain ⟨n,hn,u,hu⟩ := Cover.cover _ _ _ hbound hs.strict
  refine ⟨⟨D,tag,P,R,U,n,u⟩,hN,hs,hd,hbound,?_,hn,hu⟩
  intro a
  exact Nat.le_of_mul_le_mul_right ((rep_cap p P D.1 (capacity H A B) a).trans
    hs.capacity_bound) (by positivity)

end Word3.Orbit
