import BOne.SplitSizes
import BOne.Absorb

/-! One fixed block: the selected integer addresses and the three
bounds are for the very same layout. No assumption on the input arrays. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
namespace BOne.Seven
open BOne.Flag BOne.Binary
open scoped Classical

def volume (a k : ℕ) := 2^(a*k)
theorem volume_pos (a k : ℕ) : 0 < volume a k := Nat.pow_pos (by decide)

theorem volume_mul (a b k : ℕ) : volume a k * volume b k = volume (a+b) k := by
  rw [volume,volume,volume,←pow_add,Nat.add_mul]

theorem volume_mono {a b : ℕ} (k : ℕ) (h : a ≤ b) : volume a k ≤ volume b k :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)

theorem volume_pow (a k s : ℕ) : volume a k ^ s = volume a (k*s) := by
  rw [volume,volume,←pow_mul,Nat.mul_assoc]

def LocalLayout (p m J : ℕ) :=
  BOne.Layout (Tags p m) (Bits (length p m)) (Space J (length p m))

abbrev H (p m : ℕ) := Dg p (highBits*m)
abbrev E (p m : ℕ) := Dg p (siteBits*m)
abbrev U (p m : ℕ) := Dg p (colorBits*m)

structure Stock (p m J : ℕ) [Fact p.Prime] where
  L : BOne.Layout (Tags p m) (Bits (length p m)) (Space J (length p m))
  book : BOne.Block L (H p m) (E p m) (U p m)
  masks : ∀ t, (L.mask t).card = highBits * length p m
  word : Fintype.card (BOne.Layout.Word (Tags p m) (Bits (length p m))) ≤
    volume (wordBits+1) (length p m)
  view : views L ≤ volume (wordBits+2) (length p m)
  hole : holes L ≤ volume (maskBits+betaBits+3) (length p m)
  orbit : L.orbitCount ≤ volume (wordBits-shiftBits+2) (length p m)

variable {p J m k : ℕ}

theorem bit_count (k : ℕ) : Fintype.card (Bits k) = bits*k := by
  rw [Fintype.card_prod,Fintype.card_fin,slots]
  unfold width bits;ring

theorem words {p m J : ℕ} (hp : 1 < p) (hl : tagBits ≤ digits p)
    (hj : 0 < J) (hs : Slack J (length p m)) :
    2^Fintype.card (Bits (length p m)) * Fintype.card (Tags p m) ≤
      volume (wordBits+1) (length p m) := by
  rw [bit_count]
  have ht := (tag_range hp hl m).2
  refine (Nat.mul_le_mul_left _ ht).trans ?_
  rw [←pow_add,volume]
  apply Nat.pow_le_pow_right (by decide)
  have h := hs.large
  unfold tagBits wordBits bits;omega

theorem make_stock [Fact p.Prime] (hl : tagBits ≤ digits p)
    (hj : 0 < J) (hs : Slack J (length p m)) : Nonempty (Stock p m J) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let k := length p m
  have hk : 3 ≤ k := by have h := hs.large;unfold k;omega
  let e := split_space hp hl hj hs.large
  have hh : Fintype.card (Groups k) = width*k := Fintype.card_fin _
  have hN : 0 < Fintype.card (Groups k) := hh.symm ▸ Nat.mul_pos (by decide) (by omega)
  let _ : Nonempty (Groups k) := Fintype.card_pos_iff.mp hN
  obtain ⟨D,hv,hu⟩ := table_limits e (by omega : 0 < k) hh (rem_cap hp hl hj hs.large)
    (group_cap hj hs.large)
  let L := plan D e
  have hsrc (t : Tags p m) : (L.mask t).card = highBits*k := count_source (D.2 t)
  have hcap (t : Tags p m) : (L.mask t).card = highBits*m*digits p := by
    rw [hsrc,Nat.mul_assoc];rfl
  have hspace : (rowBits*m+highBits*m)*digits p ≤ Fintype.card (Bits k) := by
    rw [bit_count,←Nat.add_mul,Nat.mul_assoc];exact le_rfl
  obtain ⟨B⟩ := block_exists L (Nat.le_pow_clog (by decide : 1 < 2) p)
    (a:=rowBits*m) (H:=highBits*m) (E:=siteBits*m) (U:=colorBits*m)
    (by unfold rowBits tagBits highBits siteBits colorBits;omega) (tag_room p m) hcap hspace
  have hw := words hp hl hj hs
  have hview : views L ≤ volume (wordBits+2) k := by
    refine hv.trans ?_
    rw [mul_left_comm]
    exact (Nat.mul_le_mul hs.histogram hw).trans_eq (by
      change 2^k * 2^((wordBits+1)*k) = _
      rw [← pow_add,volume];congr 1;ring)
  have hhole : holes L ≤ volume (maskBits+betaBits+3) k := by
    have ht : Fintype.card (Tags p m) ≤ volume (tagBits+1) k :=
      (tag_range hp hl m).2.trans (Nat.pow_le_pow_right (by decide)
        (show tagBits*k + 3 ≤ (tagBits+1)*k by rw [Nat.add_mul];omega))
    have hg : Fintype.card (Space J k) ≤ volume (shiftBits+1) k :=
      (space_range hj hs.large).2
    refine hu.trans ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _
       hs.histogram) ht) hg).trans_eq ?_)
    simp only [volume,← pow_add]
    congr 1
    unfold tagBits shiftBits maskBits betaBits
    omega
  refine ⟨⟨L,B,hsrc,?_,hview,hhole,?_⟩⟩
  · rw [Fintype.card_prod,mul_comm]
    conv_lhs => lhs; rw [Fintype.card_fun,Fintype.card_bool]
    exact hw
  · have hg : volume shiftBits k ≤ Fintype.card (Space J k) := (space_range hj hs.large).1
    apply Nat.le_of_mul_le_mul_right _ (volume_pos shiftBits k)
    refine (Nat.mul_le_mul_left _ hg).trans (L.count_orbits.trans (hview.trans_eq ?_))
    rw [volume_mul];rfl

end BOne.Seven
