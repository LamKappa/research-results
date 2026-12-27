import Candidate.Offline2087.Interpolation
namespace Offline2087.Price
open Offline2087.Tail (q p g cov rentAt)

/- Eliminate truncated natural subtraction on valid coordinates before
passing to the real (here rational) quantities used by (5). -/
theorem cast_sub {a b : Nat} (h : b ≤ a) : ((a-b:Nat):Rat) = (a:Rat)-(b:Rat) := by
  have u := congrArg (fun z : Nat => (z:Rat)) (Nat.sub_add_cancel h)
  rw [Rat.natCast_add] at u
  grind
theorem cast_max (x y : Nat) : ((max x y:Nat):Rat) = max (x:Rat) (y:Rat) := by
  by_cases le : x ≤ y
  · rw [Nat.max_eq_right le];have := Rat.natCast_le_natCast.mpr le;grind
  · have e : y ≤ x := by omega
    rw [Nat.max_eq_left e];have := Rat.natCast_le_natCast.mpr e;grind

theorem scaled_max (x y : Nat) : ((max x y:Nat):Rat) =
    30*max ((x:Rat)/30) ((y:Rat)/30) := by
  rw [cast_max];grind

theorem factor_cast (a : Nat) (b : Rat) (k j : Nat)
    (le : a ≤ 6000) (pay : (a:Rat) = 6000*b) :
    ((if k≤j then Q-a else Q:Nat):Rat) = 6000*takeFactor k j b := by
  unfold Q takeFactor
  split
  · rw [cast_sub le,Rat.natCast_ofNat];grind
  · rw [Rat.natCast_ofNat];grind

theorem miss_cast {x : Col} (ok : x.legal) (k : Nat) :
    (miss k x:Rat) = 216000000000 * residual k (realCol x) := by
  obtain ⟨a,b,c⟩ := ok
  have m := factor_cast (72*x.a) (q*((x.a:Rat)/30)) k 0 (by omega) (by
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,Tail.q];grind)
  have n := factor_cast (72*x.b) (q*((x.b:Rat)/30)) k 1 (by omega) (by
    simp only [Rat.natCast_mul,Rat.natCast_ofNat,Tail.q];grind)
  have l := factor_cast (72*x.c+5*x.a) (q*((x.c:Rat)/30)+p*((x.a:Rat)/30)) k 2 (by omega) (by
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat,Tail.q,Tail.p];grind)
  rw [miss,Nat.sub_sub,Rat.natCast_mul,Rat.natCast_mul,m,n,l]
  simp only [residual,realCol,Col.atJ]
  grind

theorem hit_cast {x : Col} (ok : x.legal) (k : Nat) :
    ((P-miss k x:Nat):Rat) = 216000000000*(1-residual k (realCol x)) := by
  rw [cast_sub (miss_bound _ _),miss_cast ok,P,Rat.natCast_ofNat]
  grind

theorem coeff_cast {x : Col} (ok : x.legal) (i j k : Nat) :
    (coeff i j k x:Rat) =
      216000000000*(if j<i then 1-residual k (realCol x) else residual k (realCol x)) := by
  unfold coeff;split
  · exact hit_cast ok k
  · exact miss_cast ok k

theorem bonus_cast {x : Col} (ok : x.legal) (i j k : Nat) :
    (bonus i j k x:Rat) = 6480000000000 * award i k j (realCol x) := by
  unfold bonus award
  split
  · rw [Rat.natCast_mul,miss_cast ok]
    unfold realCol;grind
  · rw [Rat.mul_zero];rfl

theorem bonus_max {x y : Col} (hx : x.legal) (hy : y.legal) (i j k l : Nat) :
    ((max (bonus i j k x) (bonus i j l y):Nat):Rat) =
      6480000000000*max (award i k j (realCol x)) (award i l j (realCol y)) := by
  rw [cast_max,bonus_cast hx,bonus_cast hy]
  grind

def partialBill (i j k l : Nat) (X Y : Vector3) :=
  (residual k X + residual l Y)*earlyPiece i j X Y +
    (2-residual k X-residual l Y)*latePiece i j X Y +
    2*g*max (award i k j X) (award i l j Y)

theorem term_cast {x y : Col} (hx : x.legal) (hy : y.legal) (i j k l : Nat) :
    7*(term i j k l x y:Rat) = 259200000000000*partialBill i j k l (realCol x) (realCol y) := by
  have m : ((max (x.atJ j) (y.atJ j):Nat):Rat) = 30*xy (realCol x) (realCol y) j :=
    scaled_max ..
  simp only [term,Nat.mul_max_mul_right,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
  rw [coeff_cast hx,coeff_cast hy,m,bonus_max hx hy]
  unfold partialBill earlyPiece latePiece Tail.g
  split <;> grind

theorem three_terms (i k l : Nat) (X Y : Vector3) :
    sum3 (fun j => partialBill i j k l X Y) =
      2*quote i k l X Y + ((1-residual k X)+(1-residual l Y)) := by
  simp only [sum3,partialBill,quote,B,C]
  grind

theorem exact_grid {x y : Col} (hx : x.legal) (hy : y.legal) {i k l mode : Nat}
    (bound : Safe i k l mode x y) :
    discount i mode*quote i k l (realCol x) (realCol y) ≤
      rentAt i + (tabPrice i x+tabPrice i y)/2 := by
  have u := Rat.natCast_le_natCast.mpr bound
  have m : (priceFactor i mode:Rat) = 10000000000*discount i mode := by
    unfold discount;grind
  have n : (rent i:Rat) = 10000000000*rentAt i := by unfold Tail.rentAt;grind
  have d (v : Col) : (charge i v:Rat) = (-10000000000)*tabPrice i v := by
    unfold tabPrice;grind
  simp only [lhs,rhs,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at u
  rw [m,n,d,d,hit_cast hx,hit_cast hy,show (PG:Rat)=259200000000000 by decide +kernel,
    show (G:Rat)=1200 by decide +kernel] at u
  have h₀ := term_cast hx hy i 0 k l
  have h₁ := term_cast hx hy i 1 k l
  have h₂ := term_cast hx hy i 2 k l
  have all := three_terms i k l (realCol x) (realCol y)
  unfold sum3 at all
  have total : 7*((term i 0 k l x y:Rat) + (term i 1 k l x y:Rat) + (term i 2 k l x y:Rat)) =
      259200000000000*(2*quote i k l (realCol x) (realCol y)+
        (1-residual k (realCol x)+(1-residual l (realCol y)))) := by grind
  have v := congrArg (fun t => discount i mode*t) total
  grind

end Offline2087.Price
