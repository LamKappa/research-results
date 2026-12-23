import Candidate.EuclidWindow
namespace OnlineRTSP.Polytope

def EuclidCount (D H : Nat) := 2*digits ((2*H+1)*D)

theorem euclid_sufficient {u v : Nat} {x a b : Rat}
    (h : Witness a b x u v) (p : 1 ≤ a) {steps : Nat}
    (fuel : 2*(u:Rat)+v < (3/2:Rat)^steps) :
    ∃ i j, Witness a b (simplest steps a b) i j ∧ i ≤ u ∧ j ≤ v := by
  induction steps generalizing a b x u v with
  | zero =>
    have q := Rat.natCast_nonneg (a:=u)
    have w := Rat.natCast_le_natCast.mpr (show 1 ≤ v from h.2.2.1)
    rw [Rat.pow_zero] at fuel
    grind
  | succ n ih =>
    rw [simplest]
    split
    · rename_i e
      obtain ⟨l,t,k,num⟩ := h
      have m := Rat.le_ceil (x:=a)
      have u1 : x ≤ (u:Rat) := by
        have r := Rat.natCast_le_natCast.mpr (show 1 ≤ v from k)
        have y := Rat.mul_le_mul_of_nonneg_left r (show 0 ≤ x by grind)
        grind
      have t0 : 0 ≤ a.ceil := Rat.intCast_nonneg.mp (by grind)
      have t1 : a.ceil ≤ (u:Int) := Rat.ceil_le_iff.mpr (by rw [Rat.intCast_natCast];grind)
      exact ⟨a.ceil.toNat,1,⟨m,e,by decide,
        by rw [Rat.natCast_ofNat,Rat.mul_one,← Rat.intCast_natCast,Int.toNat_of_nonneg t0]⟩,
        by omega,k⟩
    · rename_i no
      obtain ⟨r,w,p0,less,q⟩ := fractional_numerators p h no
      have first := (near_integer p no (Rat.le_trans h.1 h.2.1)).1
      have y := Nat.le_mul_of_pos_left v (show 0 < a.floor.toNat by omega)
      have eq := Rat.natCast_le_natCast.mpr (show v+r ≤ u by omega)
      rw [Rat.natCast_add] at eq
      have r0 := Rat.natCast_nonneg (a:=r)
      rw [Rat.pow_succ] at fuel
      have budget : 2*(v:Rat)+r < (3/2:Rat)^n := by grind
      obtain ⟨i,j,t,b1,b2⟩ := ih w p0 budget
      have a1 := Nat.mul_le_mul_left a.floor.toNat b1
      exact ⟨_,_,inflate_witness p (Rat.le_trans h.1 h.2.1) no t,by omega,b1⟩

theorem euclid_limit {D H u v : Nat} (a : u ≤ H*D) (b : v ≤ D) :
    2*(u:Rat)+v < (3/2:Rat)^EuclidCount D H := by
  have q : 2*u+v ≤ (2*H+1)*D := by rw [Nat.add_mul,Nat.mul_assoc,Nat.one_mul];omega
  have w := Rat.natCast_lt_natCast.mpr (Nat.lt_of_le_of_lt q (fits _))
  rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat] at w
  have cmp := power_le (show (0:Rat) ≤ 2 by grind)
    (show (2:Rat) ≤ (3/2:Rat)^2 by grind) (digits ((2*H+1)*D))
  rw [EuclidCount,pow_times]
  grind

def grid (D : Nat) := D*D+1

theorem rational_gap {a b : Rat} {D i j r s : Nat}
    (less : a < b) (first : a*i=j) (second : b*r=s) (p : 0<i) (q : 0<r)
    (hi : i ≤ D) (hr : r ≤ D) :
    1 < (b-a)*(grid D:Rat) := by
  have pi := Rat.natCast_pos.mpr p
  have pr := Rat.natCast_pos.mpr q
  have le := Rat.mul_lt_mul_of_pos_right less (Rat.mul_pos pi pr)
  have a1 : a*(i*r:Rat)=(j:Rat)*r := by rw [←Rat.mul_assoc,first]
  have b1 : b*(i*r:Rat)=(s:Rat)*i := by rw [Rat.mul_comm (i:Rat),←Rat.mul_assoc,second]
  rw [a1,b1,←Rat.natCast_mul,←Rat.natCast_mul] at le
  have strict := Rat.natCast_lt_natCast.mp le
  have nat := Rat.natCast_le_natCast.mpr (show j*r+1 ≤ s*i from strict)
  rw [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_mul,Rat.natCast_ofNat] at nat
  have top := Rat.natCast_le_natCast.mpr (Nat.mul_le_mul hi hr)
  rw [Rat.natCast_mul,Rat.natCast_mul] at top
  have v := Rat.mul_le_mul_of_nonneg_left top (show 0 ≤ b-a by grind)
  rw [grid,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
  grind

theorem unique_rational {a b x y : Rat} {u v i j D : Nat} (w : Witness a b x u v)
    (z : Witness a b y i j) (first : v ≤ D) (second : j ≤ D) (small : (b-a)*grid D ≤ 1) :
    x=y := by
  have n := Rat.natCast_nonneg (a:=grid D)
  obtain ⟨l,h,p,ex⟩ := w
  obtain ⟨r,t,q,ey⟩ := z
  by_cases left : x < y
  · have k := rational_gap left ex ey p q first second
    have b := Rat.mul_le_mul_of_nonneg_right (show y-x ≤ b-a by grind) n
    grind
  by_cases right : y < x
  · have k := rational_gap right ey ex q p second first
    have f := Rat.mul_le_mul_of_nonneg_right (show x-y ≤ b-a by grind) n
    grind
  grind

theorem reconstructed {a b x : Rat} {u v D H : Nat} (w : Witness a b x u v) (pos : 1 ≤ a)
    (pu : u ≤ H*D) (pv : v ≤ D) (small : (b-a)*grid D ≤ 1) :
    simplest (EuclidCount D H) a b=x := by
  obtain ⟨i,j,t,_,q⟩ := euclid_sufficient w pos (euclid_limit pu pv)
  exact unique_rational t w (Nat.le_trans q pv) pv small

end OnlineRTSP.Polytope
