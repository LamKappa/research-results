import BOne.WordCalc
import Word3.KronAlgebra
import Word3.SeriesSum

/-! The numerical ordering of the menu, including its default
zero pair. Its height is a polynomial in the digit dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace BOne.MenuCode
open Word3 Word3.Ram Word3.Rank Word3.Rank.FieldRam Word3.Rank.Packed
variable {X : Type} {C : Ram.Context X} {p K n : ℕ} [hp : Fact p.Prime]
    {d j : X → ℕ}

def serial (v : Index p n K) :=
  pack v.1 * fieldCount p n K + pack v.2

theorem below (v : Index p n K) : serial v < height p n K := by
  rw [height,sq]
  exact Kron.block_lt (pack_lt _) (pack_lt _)

theorem decode (v : Index p n K) : atRow p n K (serial v) = v := by
  have h := pack_lt v.2
  have y : 0 < p^extensionDegree p n K := Nat.pow_pos hp.out.pos
  unfold serial fieldCount atRow
  dsimp only
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ y,Nat.div_eq_of_lt h,Nat.zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h,unpack_pack,unpack_pack]

theorem encode {i : ℕ} (h : i < height p n K) : serial (atRow p n K i) = i := by
  have y : 0 < p^extensionDegree p n K := Nat.pow_pos hp.out.pos
  have hi : i / p^extensionDegree p n K < p^extensionDegree p n K :=
    (Nat.div_lt_iff_lt_mul y).mpr (by rw [height,sq] at h; exact h)
  unfold serial atRow fieldCount
  dsimp only
  rw [pack_unpack hi,pack_unpack (Nat.mod_lt _ y),Nat.div_add_mod']

theorem zero : serial (p:=p) (n:=n) (K:=K) (0,0) = 0 := by
  simp [serial,pack]

theorem height_read (p K : ℕ) [Fact p.Prime] (h : Width C d) :
    NatFast C (fun x => height p (d x) K) := by
  have t : NatFast C (fun x => fieldSizeTarget p (d x) K) :=
    (NatFast.const C 2).max ((NatFast.const C _).mul h.read)
  exact ((Width.clog t (Fact.out : p.Prime).one_lt).capacity p).pow 2

omit hp in
theorem height_short (p K : ℕ) [Fact p.Prime] (h : Width C d) :
    Tiny C.n (fun x => height p (d x) K) :=
  ((budget p K h).pow 2).of_le fun _ => Nat.pow_le_pow_left (degree_upper p _ K) _

theorem height_pos (p n K : ℕ) [hp : Fact p.Prime] : 0 < height p n K :=
  Nat.pow_pos (Nat.pow_pos hp.out.pos)

end BOne.MenuCode
