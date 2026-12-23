import Candidate.OffsetQuote
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}

variable {a b : Record16} {xs : List Coord}

def lineLeft (a b : Record16) := dotNat a b + 16*bound1 + padding*step
def lineRight (a b : Record16) (w : Nat) := (norm a+norm b)*offset+w*step

theorem to_price {b x y n step : Nat} {r : Int}
    (cap : x+b*step≤y+n*step) (bound : r≤(x:Int)-(y:Int)) :
    r≤((n:Int)-(b:Int))*(step:Int) := by
  have m := Int.ofNat_le.mpr cap
  simp only [Int.natCast_add,Int.natCast_mul] at m
  rw [Int.sub_mul];omega

theorem intake (ha : covered a=true) (hb : covered b=true)
    (cap : lineLeft a b≤lineRight a b n) : products a b≤priceAt n := by
  have u := projected ha hb
  rw [exact_all,show features.length=16 from rfl] at u
  unfold lineLeft lineRight at cap
  have k : up16 a b ≤ ((n:Int)-(padding:Int))*10000000000000000 := by
    exact to_price (b:=padding) (step:=step) cap u
  have y := Rat.intCast_le_intCast.mpr k
  rw [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_natCast,
    Rat.intCast_ofNat] at y
  have z := Rat.le_trans (up16_bound a b) y
  unfold priceAt;unfold scaleD at z;grind

theorem coordinate_size (aa : covered a xs=true) (bb : covered b xs=true) :
    dotNat a b xs≤xs.length*(2*offset*(2*offset)) ∧ norm a xs≤xs.length*(2*offset) := by
  induction xs with
  | nil => simp [dotNat,norm]
  | cons v xs ih =>
    obtain ⟨m,k⟩ := Bool.and_eq_true_iff.mp aa
    obtain ⟨n,y⟩ := Bool.and_eq_true_iff.mp bb
    have ⟨h,g⟩ := ih k y
    have p := (shifted m).1
    have q := (shifted n).1
    have e := Nat.mul_le_mul p q
    simp only [dotNat,norm,List.foldr_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem small_left (aa : covered a=true) (bb : covered b=true) : lineLeft a b<flag := by
  have k := (coordinate_size aa bb).1
  rw [show features.length=16 from rfl] at k
  have m : 16*(2*offset*(2*offset))+16*bound1+padding*step<flag := by decide +kernel
  unfold lineLeft;omega

theorem small_right (aa : covered a=true) (bb : covered b=true) (w : n≤2*padding) :
    lineRight a b n<radix := by
  have u := (coordinate_size aa bb).2
  have v := (coordinate_size bb aa).2
  rw [show features.length=16 from rfl] at u v
  have x := Nat.mul_le_mul_right offset (Nat.add_le_add u v)
  have y := Nat.mul_le_mul_right step w
  have z : (16*(2*offset)+16*(2*offset))*offset+2*padding*step<radix := by decide +kernel
  exact Nat.lt_of_le_of_lt (Nat.add_le_add x y) z

end OnlineRTSP.Deterministic.Columns

