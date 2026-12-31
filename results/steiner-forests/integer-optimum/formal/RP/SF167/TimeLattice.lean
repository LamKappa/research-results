import RP.Tempo.Process
import RP.SF167.BitSize

namespace Tempo
open QCode Finset R67
/-- A common denominator is needed only in the binary tariff. The
exponent is also a magnitude bound, independent of the size of the grid. -/
structure Chart where
  bits : ℕ
  den : ℕ
  pos : 0<den
  width : den ≤ 2^bits
namespace Chart
def accepts (d : Chart) (m : Scale) (q : ℚ) :=
  m=.limbs → R67.Narrow d.den ((2:ℚ)^d.bits) q
def grow (d : Chart) (n : ℕ) : Chart where
  bits := d.bits+2*n
  den := d.den*2^n
  pos := Nat.mul_pos d.pos (by positivity)
  width := by
    rw [pow_add]
    exact Nat.mul_le_mul d.width (Nat.pow_le_pow_right (by decide) (by omega))
def combine (d e : Chart) : Chart where
  bits := d.bits+e.bits
  den := d.den*e.den
  pos := Nat.mul_pos d.pos e.pos
  width := (Nat.mul_le_mul d.width e.width).trans_eq (pow_add ..).symm

variable {m : Scale} {d e : Chart} {x y : ℚ}
theorem accepts.room_le (hx : d.accepts m x) : room m x ≤ 6+4*d.bits := by
  cases m with
  | cells => rw [rat_volume];simp only [Scale.volume];omega
  | limbs =>
    have hb := (hx rfl).fits d.pos d.width le_rfl
    have hh := width_le hb.2 hb.1
    have ht := space_upper .limbs x
    rw [digits] at ht
    omega

theorem accepts.subgrid (hx : d.accepts m x)
    (hd : d.den ∣ e.den) (he : d.bits ≤ e.bits) : e.accepts m x :=
  fun hm => (hx hm).relax hd (pow_le_pow_right₀ (by norm_num) he)

theorem accepts.lift1 (hx : d.accepts m x) (e : Chart) : (combine d e).accepts m x :=
  hx.subgrid (Nat.dvd_mul_right ..) (Nat.le_add_right ..)
theorem accepts.lift2 (hx : d.accepts m x) (e : Chart) : (combine e d).accepts m x :=
  hx.subgrid (Nat.dvd_mul_left ..) (Nat.le_add_left ..)

theorem accepts.raise (hx : d.accepts m x) (j : ℕ) :
    (d.grow j).accepts m x :=
  hx.subgrid (Nat.dvd_mul_right ..) (Nat.le_add_right ..)

theorem accepts.weaken {n j : ℕ} (hx : (d.grow n).accepts m x) (h : n ≤ j) :
    (d.grow j).accepts m x :=
  hx.subgrid (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ h)) (by simp only [grow];omega)

theorem number (q : ℚ) :
    |q|≤(2:ℚ)^breadth q := by
  have he : (q.num.natAbs:ℚ) = |q| * q.den := by
    rw [Nat.cast_natAbs,Int.cast_abs,← Rat.mul_den_eq_num,abs_mul,
      abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℚ) ≤ q.den)]
  have hd : (1:ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  calc
    |q| ≤ |q| * q.den := le_mul_of_one_le_right (abs_nonneg _) hd
    _ = _ := he.symm
    _ ≤ _ := by exact_mod_cast limit_num q

theorem common (m : Scale) (w : Word) :
    ∃ d : Chart,d.bits ≤ m.size w ∧ ∀ q ∈ w,d.accepts m q := by
  cases m with
  | cells => exact ⟨⟨0,1,by decide,by decide⟩,Nat.zero_le _,fun _ _ hm => nomatch hm⟩
  | limbs =>
    induction w with
    | nil => exact ⟨⟨0,1,by decide,by decide⟩,le_rfl,by simp⟩
    | cons a w ih =>
      obtain ⟨d,hd,h⟩ := ih
      let e : Chart := ⟨breadth a,a.den,a.den_pos,limit_den a⟩
      have he : e.accepts .limbs a := fun _ => ⟨OnGrid.own _,number _⟩
      refine ⟨e.combine d,?_,?_⟩
      · rw [Scale.more]
        have := space_lower .limbs a
        rw [rat_volume,digits] at this
        exact Nat.add_le_add this hd
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact he.lift1 _
      exact (h _ hq).lift2 _

end Chart
end Tempo
