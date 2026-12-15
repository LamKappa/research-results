import Evidence.Control
import Evidence.Rate

/-! Separation between ordinary bit work and product invocations. -/
namespace MinPlus.Control
open RealT4
noncomputable section

def ordinary (z : Nat) :=
  (2*(z+2)+3 + z*(194+47*z) + 40 + (4*z+30)) * fee z

def calls (z : Nat) := z*(4+z)+1

theorem limit_bound (p : Nat → Nat → Nat) (L z : Nat) :
    limit p L z ≤ Wire.volume L * ordinary z +
      calls z * p (Wire.volume L) ((z+2)*3) := by
  have hl := Rate.npositive L
  have ht : L+2 ≤ 2*Wire.volume L := by omega
  have he : inCost L z ≤ 2*Wire.volume L*((z+2)*fee z) +
      2*Wire.volume L*fee z + Wire.volume L*fee z :=
    Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ ht) (Nat.mul_le_mul_right _ ht))
      (Nat.mul_le_mul_right _ hl)
  unfold limit
  apply (Nat.add_le_add_right he _).trans
  unfold ordinary calls
  exact le_of_eq (by ring)

theorem ordinary_bound (z : Nat) : ordinary z ≤ 10^20*(z+10)^5 := by
  have h : 2*(z+2)+3 + z*(194+47*z) + 40 + (4*z+30) ≤ 500*(z+10)^2 := by
    nlinarith only [Nat.zero_le z,sq_nonneg z]
  have t : fee z ≤ (300000*(z+10))^3 := Nat.pow_le_pow_left (by
    omega) _
  calc
    _ ≤ 500*(z+10)^2 * (300000*(z+10))^3 := Nat.mul_le_mul h t
    _ = 13500000000000000000*(z+10)^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem calls_bound (z : Nat) : calls z ≤ (z+10)^2 := by
  unfold calls
  nlinarith only [Nat.zero_le z]

theorem solve {e : Engine} {p : Nat → Nat → Nat}
    (hE : Contract e p) (hp : Mono p) (a b : List Wire.Word) :
    let L := a.length+b.length
    let z := Wire.B a b
    (run e a b).val = (Wire.machine a b).val ∧
    Signed.Solved (a.map Wire.read) (b.map Wire.read) ((run e a b).val.map Wire.unpack) ∧
    (run e a b).cost ≤ Wire.volume L * (10^20*(z+10)^5) +
      (z+10)^2 * p (Wire.volume L) ((z+2)*3) := by
  obtain ⟨e1,e2,e3⟩ := verified hE hp a b
  exact ⟨e1,e2,e3.trans ((limit_bound _ _ _).trans (Nat.add_le_add
    (Nat.mul_le_mul_left _ (ordinary_bound _)) (Nat.mul_le_mul_right _ (calls_bound _))))⟩

/-- Header fields and direct indexes of individual arrays. Loop indices are
separate from the values stored in the array. The latter may be full records.
Array pointers here are relative to their named tables. -/
theorem headers (a b : List Wire.Word) :
    let f := (front a b).val.f
    let z := Wire.B a b
    let L := a.length+b.length
    let u := 3*(z+2)
    f.d ≤ z ∧ f.w ≤ z ∧ f.u ≤ u ∧ L < f.N ∧ 4*f.n ≤ 2^u ∧
    f.R ≤ 2^u ∧ (front a b).val.T ≤ 2^z ∧
    (front a b).val.slots < f.N ∧
    L*(z+2) < 2^(2*(z+2)) := by
  rw [front_val]
  intro f z L u
  have hf : f.Good := good _ _
  have hd : f.d ≤ z := (Wire.widths a b).1
  have hw : f.w ≤ z := (Wire.widths a b).2.1
  have hu : f.u ≤ u := by unfold Frame.u u; omega
  have hn : L < f.N := by
    change L < pad (size (a.map Wire.read) (b.map Wire.read))
    simp only [size,List.length_map]
    exact (sizes _).1
  have he := Nat.pow_le_pow_right (show 0 < 2 by decide) hu
  have hR : f.R ≤ 2^f.u := by
    change f.R ≤ AP.lim f.u
    rw [← f.big]
    have := Frame.roomR hf
    simpa using Nat.pow_le_pow_right (show 0 < f.R by omega) (show 1 ≤ 3 by decide)
  have hm : Signed.m (a.map Wire.read) (b.map Wire.read) ≤ f.w := by
    unfold f input frame; dsimp only; omega
  have hslots : (input a b).slots < f.N := by
    change Signed.slots (a.map Wire.read) (b.map Wire.read) < _
    simp only [Signed.slots,List.length_map]
    unfold L at hn
    split <;> omega
  have hL : L < 2^(z+2) := (fits_bits _).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold z Wire.B L; omega))
  have hZ : z+2 < 2^(z+2) := Nat.lt_two_pow_self
  refine ⟨hd, hw, hu, hn, (Frame.span hf).trans he, hR.trans he,
    Nat.pow_le_pow_right (by decide) (hm.trans hw), hslots, ?_⟩
  rw [two_mul,pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hL hZ

end
end MinPlus.Control
