import BOne.BlockBounds
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Normed

/-! Integral block sizes. A normalization unit contains 210,000,000
binary places. The prime and the flag length are fixed before increasing
the number m of digit units. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
namespace BOne.Seven
open BOne.Flag Filter Topology
open scoped Classical

abbrev tagBits := 9757860
abbrev shiftBits := 77943600
abbrev betaBits := 38684100
abbrev saveBits := 39259500
abbrev rowBits := 239214780
abbrev highBits := 132052830
abbrev siteBits := 77947170
abbrev colorBits := 38972640
abbrev tailBits := 38974530
abbrev wordBits := 381025470
abbrev layerBits := 341765970
abbrev viewBits := 342341370
abbrev maskBits := 140924700

def digits (p : ℕ) := Nat.clog 2 p
def length (p m : ℕ) := m * digits p
def tagDim (p m : ℕ) := Nat.clog 7 (p^(tagBits*m))
def stride (J k : ℕ) := Nat.clog (7^J) (2^(shiftBits*k))

abbrev Tags (p m : ℕ) := Fin (tagDim p m) → S
abbrev Chunk (J k : ℕ) := Fin (stride J k) → S
abbrev Space (J k : ℕ) := Grid (Chunk J k) J
abbrev Rem (p m J : ℕ) := Fin (stride J (length p m)*J-tagDim p m)
abbrev Groups (k : ℕ) := Fin (width*k)
abbrev Bits (k : ℕ) := Groups k × S

variable {p m k J : ℕ}

theorem exact_costs :
    rowBits+tagBits = highBits+siteBits+colorBits ∧ rowBits+highBits = bits ∧
    highBits+siteBits = unit ∧ colorBits+tailBits = siteBits ∧
    bits+tagBits = wordBits ∧ shiftBits=betaBits+saveBits ∧
    wordBits-saveBits=layerBits ∧ wordBits-betaBits=viewBits ∧
    saveBits+tagBits+4376540*21=maskBits := by decide

private theorem fit {q x : ℕ} (hq : 1 < q) (hx : 0 < x) :
    x ≤ q ^ Nat.clog q x ∧ q ^ Nat.clog q x ≤ q*x := by
  refine ⟨Nat.le_pow_clog hq _,?_⟩
  by_cases h : 1 < x
  · have ht := Nat.pow_pred_clog_lt_self hq h
    have he := Nat.clog_pos hq h
    calc
      _ = q*q^(Nat.clog q x).pred := by
        rw [←pow_succ',show (Nat.clog q x).pred + 1 = Nat.clog q x from Nat.succ_pred_eq_of_pos he]
      _ ≤ _ := Nat.mul_le_mul_left _ ht.le
  · have e : x = 1 := by omega
    simp [e]
    omega

theorem length_pos (hp : 1 < p) (hm : 0 < m) : 0 < length p m :=
  Nat.mul_pos hm (Nat.clog_pos (by decide) hp)

theorem tag_card (p m : ℕ) : Fintype.card (Tags p m) = 7^tagDim p m := by
  rw [Fintype.card_fun,slots,Fintype.card_fin]

theorem tag_room (p m : ℕ) : p^(tagBits*m) ≤ Fintype.card (Tags p m) :=
  (Nat.le_pow_clog (by decide : 1 < 7) _).trans_eq (tag_card p m).symm

theorem tag_range (hp : 1 < p) (hl : tagBits ≤ digits p) (m : ℕ) :
    2^(9757859 * length p m) ≤ Fintype.card (Tags p m) ∧
    Fintype.card (Tags p m) ≤ 2^(tagBits * length p m + 3) := by
  have h : (digits p - 1)*tagBits ≥ 9757859*digits p := by unfold tagBits at *;omega
  have hb : 2^(digits p - 1) ≤ p :=
    (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hp).le
  constructor
  · apply le_trans _ (tag_room p m)
    refine le_trans ?_ (Nat.pow_le_pow_left hb (tagBits*m))
    rw [←pow_mul,length]
    apply Nat.pow_le_pow_right (by decide)
    exact (show 9757859*(m*digits p) = (9757859*digits p)*m by ring).trans_le
      ((Nat.mul_le_mul_right m h).trans_eq (by ring))
  · rw [tag_card]
    apply (fit (by decide : 1 < 7) (Nat.pow_pos (by omega : 0 < p))).2.trans
    have h₂ := Nat.le_pow_clog (by decide : 1 < 2) p
    apply (Nat.mul_le_mul (by decide : 7 ≤ 2^3) (Nat.pow_le_pow_left h₂ _)).trans_eq
    rw [←pow_mul,←pow_add,length]
    unfold digits
    congr 1
    ring

theorem space_card (J k : ℕ) : Fintype.card (Space J k) = (7^J)^stride J k := by
  simp only [Chunk,Fintype.card_fun,Fintype.card_fin,slots,←pow_mul]
  rw [Nat.mul_comm (stride J k)]

theorem space_range (hj : 0 < J) (size : 3*J ≤ k) :
    2^(shiftBits*k) ≤ Fintype.card (Space J k) ∧
    Fintype.card (Space J k) ≤ 2^((shiftBits+1)*k) := by
  rw [space_card]
  obtain ⟨lo,hi⟩ := fit (Nat.one_lt_pow hj.ne' (by decide : 1 < 7))
    (Nat.pow_pos (n:=shiftBits*k) (by decide : 0 < 2))
  refine ⟨lo,hi.trans ?_⟩
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 7 ≤ 2^3) J)).trans
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul];omega)

theorem stride_pos (hj : 0 < J) (hk : 0 < k) : 0 < stride J k :=
  Nat.clog_pos (Nat.one_lt_pow hj.ne' (by decide))
    (Nat.one_lt_pow (Nat.mul_pos (by decide : 0 < shiftBits) hk).ne' (by decide))

theorem chunk_size (hj : 0 < J) (hk : 0 < k) : 3 ≤ Fintype.card (Chunk J k) := by
  rw [Fintype.card_fun,Fintype.card_fin,slots]
  exact Nat.le_trans (by decide : 3 ≤ 7) (Nat.le_self_pow (stride_pos hj hk).ne' _)

end BOne.Seven
