import Evidence.ControlBase

/-!
The input consists of two consecutive streams with separate end markers.
A word has a sign, its magnitude digits, and an end marker. The first
pass has no width parameter. Every column, including the end markers,
pays by the *current absolute address*. The stream may contain arbitrarily
many redundant zero digits. The pass returns the count and width needed by
the second pass. Addresses in the normalized working areas start anew.
-/
namespace MinPlus.Control
open RealT4
noncomputable section

structure Cursor where
  pos : Nat
  count : Nat
  width : Nat

def rawStep (i : Nat) := (100*(bits i+10))^3
def token (z : Nat) := (1000*(z+10))^3
def span (l z : Nat) := (l+2)*(z+2)

def scanBits : Nat → List Bool → Run Nat
  | i, [] => ⟨i+1,rawStep i⟩
  | i, _::xs =>
    let t := scanBits (i+1) xs
    ⟨t.val,rawStep i + t.cost⟩

def update (s : Cursor) (j : Nat) : Cursor :=
  ⟨j, s.count+1, max s.width (j-s.pos-2)⟩

def scanWords : Cursor → List Wire.Word → Run Cursor
  | s, [] => ⟨⟨s.pos+1,s.count,max s.width 1⟩,rawStep s.pos⟩
  | s, a::xs =>
    let w := scanBits (s.pos+1) a.2
    let r := scanWords (update s w.val) xs
    -- The word-final update uses the current end address, not the shorter
    -- address at which the scan of the magnitude started.
    ⟨r.val,rawStep s.pos+w.cost+rawStep w.val+r.cost⟩

def prescan (a b : List Wire.Word) : Run Cursor :=
  let x := scanWords ⟨0,0,1⟩ a
  let y := scanWords x.val b
  let z := y.val.width + bits y.val.count + 6
  ⟨⟨y.val.pos,y.val.count,z⟩,x.cost+y.cost+rawStep y.val.pos⟩

def cells : List Wire.Word → Nat
  | [] => 1
  | x::xs => x.2.length + 2 + cells xs

theorem bits_end (i : Nat) (xs : List Bool) : (scanBits i xs).val = i+xs.length+1 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [scanBits]
    dsimp only
    rw [ih,List.length_cons]
    omega

theorem words_end (s : Cursor) (xs : List Wire.Word) :
    (scanWords s xs).val = ⟨s.pos+cells xs,s.count+xs.length,max s.width (Wire.width xs)⟩ := by
  induction xs generalizing s with
  | nil =>
    -- Empty streams retain the minimum width of one.
    simp only [scanWords,cells,List.length_nil,Nat.add_zero,Wire.width]
  | cons a xs ih =>
    simp only [scanWords,bits_end,ih,update,cells,List.length_cons,Wire.width]
    congr 1 <;> omega

theorem input_size (a b : List Wire.Word) :
    (prescan a b).val = ⟨cells a+cells b,a.length+b.length,Wire.B a b⟩ := by
  have ha := (Signed.width_pos _).trans_le (Wire.read_bound a)
  simp only [prescan,words_end,Nat.zero_add,Wire.B,Wire.digits]
  rw [show max 1 (Wire.width a) = Wire.width a by omega]

theorem cells_le {x : List Wire.Word} {z : Nat} (h : Wire.width x ≤ z) :
    cells x ≤ x.length*(z+2)+1 := by
  induction x with
  | nil => simp [cells]
  | cons a xs ih =>
    rw [Wire.width] at h
    have ht := ih (by omega)
    rw [cells,List.length_cons,Nat.succ_mul]
    omega

theorem raw_span (a b : List Wire.Word) :
    (prescan a b).val.pos + 1 ≤ span (a.length+b.length) (Wire.B a b) := by
  have x := cells_le (x:=a) (z:=Wire.B a b) (by unfold Wire.B Wire.digits; omega)
  have y := cells_le (x:=b) (z:=Wire.B a b) (by unfold Wire.B Wire.digits; omega)
  rw [input_size,span,Nat.add_mul,Nat.add_mul]
  dsimp only; omega

theorem raw_width (a b : List Wire.Word) :
    span (a.length+b.length) (Wire.B a b) < 2^(2*(Wire.B a b + 2)) := by
  let z := Wire.B a b
  let L := a.length+b.length
  have ht : L < 2^z := (fits_bits _).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold z Wire.B L; omega))
  have hp := Nat.two_pow_pos z
  have hl : L+2 < 2^(z+2) := by rw [pow_add]; omega
  have hw : z+2 < 2^(z+2) := Nat.lt_two_pow_self
  rw [span,two_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hl hw

theorem address_cost {i z : Nat} (hi : i < 2^(2*(z+2))) : rawStep i ≤ token z := by
  have h := bits_mono hi.le
  rw [bits, bits, Nat.log2_two_pow] at h
  unfold rawStep token bits
  apply Nat.pow_le_pow_left; omega

/-- A cursor carries only the number of complete words and the maximum
magnitude length so far. Both are bounded by the current address plus one,
even before the width is known. -/
def Cursor.ok (s : Cursor) := s.count ≤ s.pos ∧ s.width ≤ s.pos+1

theorem update_ok {s : Cursor} (hs : s.ok) (x : List Bool) :
    (update s (scanBits (s.pos+1) x).val).ok := by
  unfold Cursor.ok at hs ⊢; unfold update
  rw [bits_end]
  dsimp only; omega

theorem close_ok {s : Cursor} (hs : s.ok) (x : List Wire.Word) :
    (scanWords s x).val.ok := by
  induction x generalizing s with
  | nil =>
    simp only [scanWords, Cursor.ok]
    unfold Cursor.ok at hs; omega
  | cons a xs ih => exact ih (update_ok hs a.2)

theorem bits_price {i z : Nat} {xs : List Bool}
    (hi : i+xs.length+1 < 2^(2*(z+2))) :
    (scanBits i xs).cost ≤ (xs.length+1)*token z := by
  induction xs generalizing i with
  | nil =>
    simpa [scanBits] using address_cost (show i < 2^(2*(z+2)) by omega)
  | cons x xs ih =>
    rw [List.length_cons] at hi
    have ht := ih (i:=i+1) (by omega)
    have he := address_cost (show i < 2^(2*(z+2)) by omega)
    rw [scanBits,List.length_cons,Nat.succ_mul]
    dsimp only; omega

theorem words_price {s : Cursor} {xs : List Wire.Word} {z : Nat} (hs : s.ok)
    (hi : s.pos+cells xs < 2^(2*(z+2))) :
    (scanWords s xs).cost ≤ 2*cells xs*token z := by
  induction xs generalizing s with
  | nil =>
    rw [cells] at hi
    have e := address_cost (show s.pos < 2^(2*(z+2)) by omega)
    rw [scanWords,cells]
    dsimp only; omega
  | cons x xs ih =>
    rw [cells] at hi
    have ht := ih (update_ok hs x.2) (by simp only [update,bits_end]; omega)
    have ha := address_cost (show s.pos < 2^(2*(z+2)) by omega)
    have hb := bits_price (i:=s.pos+1) (xs:=x.2) (z:=z) (by omega)
    have hc := address_cost (i:=(scanBits (s.pos+1) x.2).val) (z:=z) (by rw [bits_end]; omega)
    rw [scanWords,cells]
    dsimp only
    nlinarith only [ht,ha,hb,hc,Nat.zero_le (token z),Nat.zero_le (x.2.length*token z)]

theorem prescan_cost (a b : List Wire.Word) :
    (prescan a b).cost ≤ 2*span (a.length+b.length) (Wire.B a b)*token (Wire.B a b) := by
  let z := Wire.B a b
  have ht := raw_span a b
  rw [input_size] at ht
  dsimp only at ht
  have hw : cells a+cells b < 2^(2*(z+2)) := (Nat.lt_of_succ_le ht).trans (raw_width a b)
  have h0 : Cursor.ok ⟨0,0,1⟩ := by unfold Cursor.ok; decide
  have ha := words_price (xs:=a) (z:=z) h0 (by dsimp only; omega)
  have hb := words_price (xs:=b) (z:=z) (close_ok h0 a) (by rw [words_end]; dsimp only; omega)
  have hc := address_cost hw
  have hm := Nat.mul_le_mul_right (token z) ht
  simp only [prescan,words_end,Nat.zero_add] at hb ⊢
  unfold z at *
  nlinarith only [ha,hb,hc,hm,Nat.zero_le (token (Wire.B a b))]

end
end MinPlus.Control
