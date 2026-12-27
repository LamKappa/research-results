import Candidate.Offline2087.Table

/-! §6.2. A Bernstein check on *both* triangles of each cell, including the diagonal.
The column entries and taxes are stored as nonnegative magnitudes. -/
namespace Offline2087.Price

structure Point where
  x : Nat
  y : Nat

def lineCost (j : Nat) (u v : Point) :=
  max u.x u.y * E j v.x + (30 - min u.x u.y) * L j v.y
def pairOK (j : Nat) (u v : Point) :=
  decide (60 * tax j ≤ lineCost j u v + lineCost j v u)
def tripleOK (j : Nat) (u v w : Point) :=
  pairOK j u u && pairOK j v v && pairOK j w w &&
  pairOK j u v && pairOK j v w && pairOK j u w
def cellOK (j x y : Nat) :=
  tripleOK j ⟨x,y⟩ ⟨x+1,y⟩ ⟨x+1,y+1⟩ &&
  tripleOK j ⟨x,y⟩ ⟨x,y+1⟩ ⟨x+1,y+1⟩

def bandOK (j : Nat) :=
  (List.range 30).all fun x => (List.range 30).all (cellOK j x)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem first_band : bandOK 0 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem second_band : bandOK 1 = true := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem last_band : bandOK 2 = true := by decide +kernel

theorem all_cells {j x y : Nat} (hj : j < 3) (hx : x < 30) (hy : y < 30) :
    cellOK j x y = true := by
  have t : bandOK j = true := by
    have : j=0 ∨ j=1 ∨ j=2 := by omega
    rcases this with rfl | rfl | rfl
    · exact first_band
    · exact second_band
    · exact last_band
  exact List.all_eq_true.mp (List.all_eq_true.mp t x (List.mem_range.mpr hx))
    y (List.mem_range.mpr hy)

structure Form where
  u : Rat
  v : Rat
  e : Rat
  l : Rat

def face (j : Nat) (x : Point) : Form :=
  ⟨(max x.x x.y : Nat), (30 - min x.x x.y : Nat), E j x.x, L j x.y⟩
def pairPrice (x y : Form) := x.u*y.e+x.v*y.l

theorem hold {x y : Point} {j : Nat} (h : pairOK j x y = true) :
    2*(30*(tax j:Rat)) ≤ pairPrice (face j x) (face j y) + pairPrice (face j y) (face j x) := by
  have a := Rat.natCast_le_natCast.mpr (of_decide_eq_true h)
  simp only [lineCost,Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at a
  unfold pairPrice face
  grind

def interp (a b c : Rat) (x y z : Form) : Form :=
  ⟨a*x.u+b*y.u+c*z.u,a*x.v+b*y.v+c*z.v,a*x.e+b*y.e+c*z.e,a*x.l+b*y.l+c*z.l⟩

set_option maxHeartbeats 800000 in
theorem convex_price (x y z : Form) {a b c T : Rat}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1)
    (h₁ : 2*T ≤ pairPrice x x + pairPrice x x)
    (h₂ : 2*T ≤ pairPrice y y + pairPrice y y)
    (h₃ : 2*T ≤ pairPrice z z + pairPrice z z)
    (h₄ : 2*T ≤ pairPrice x y + pairPrice y x)
    (h₅ : 2*T ≤ pairPrice y z + pairPrice z y)
    (h₆ : 2*T ≤ pairPrice x z + pairPrice z x) :
    T ≤ pairPrice (interp a b c x y z) (interp a b c x y z) := by
  have e : ((a+b+c)*(a+b+c))*T=T := by rw [hs];grind
  have e₁ := Rat.mul_le_mul_of_nonneg_left h₁ (Rat.mul_nonneg ha ha)
  have e₂ := Rat.mul_le_mul_of_nonneg_left h₂ (Rat.mul_nonneg hb hb)
  have e₃ := Rat.mul_le_mul_of_nonneg_left h₃ (Rat.mul_nonneg hc hc)
  have e₄ := Rat.mul_le_mul_of_nonneg_left h₄ (Rat.mul_nonneg ha hb)
  have e₅ := Rat.mul_le_mul_of_nonneg_left h₅ (Rat.mul_nonneg hb hc)
  have e₆ := Rat.mul_le_mul_of_nonneg_left h₆ (Rat.mul_nonneg ha hc)
  simp only [pairPrice,interp] at *
  grind

theorem inside {j : Nat} {x y z : Point} {a b c : Rat}
    (t : tripleOK j x y z = true) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c=1) :
    let v := interp a b c (face j x) (face j y) (face j z)
    30*(tax j:Rat) ≤ pairPrice v v := by
  simp only [tripleOK,Bool.and_eq_true] at t
  obtain ⟨⟨⟨⟨⟨e₁,e₂⟩,e₃⟩,e₄⟩,e₅⟩,e₆⟩ := t
  exact convex_price _ _ _ ha hb hc hs (hold e₁) (hold e₂) (hold e₃) (hold e₄) (hold e₅) (hold e₆)

def linear (q : Nat → Nat) (i : Nat) (r : Rat) :=
  (1-r)*(q i:Rat)+r*(q (i+1):Rat)

theorem largeX (a b : Nat) (s t : Rat) (hb : b ≤ a) (h : t ≤ s) :
    max ((a:Rat)+s) ((b:Rat)+t) = (a:Rat)+s ∧
    30 - min ((a:Rat)+s) ((b:Rat)+t) = 30-((b:Rat)+t) := by
  have := Rat.natCast_le_natCast.mpr hb
  grind

theorem point_spec (j x y : Nat) (hx : x ≤ 30) (hy : y ≤ 30) :
    face j ⟨x,y⟩ =
      ⟨max (x:Rat) (y:Rat), 30-min (x:Rat) (y:Rat), E j x, L j y⟩ := by
  have k : min x y ≤ 30 := by omega
  have a : ((30-min x y:Nat):Rat)=30-((min x y:Nat):Rat) := by
    have t := congrArg (fun u : Nat => (u:Rat)) (Nat.sub_add_cancel k)
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at t
    grind
  unfold face
  by_cases le : x ≤ y
  · have := Rat.natCast_le_natCast.mpr le
    rw [a,Nat.max_eq_right le,Nat.min_eq_left le]
    congr 1 <;> grind
  · have lt : y ≤ x := by omega
    have := Rat.natCast_le_natCast.mpr lt
    rw [a,Nat.max_eq_left lt,Nat.min_eq_right lt]
    congr 1 <;> grind

/-- The ordering of offsets fixes one of the two possible triangles.
A coordinate change across the diagonal is dealt with inside that cell. -/
theorem upper_half (x y : Nat) (s t : Rat) (p : 0 ≤ t) (q : t ≤ s) (r : s ≤ 1) :
    (1-s)*max (x:Rat) y + (s-t)*max ((x:Rat)+1) y +
        t*max ((x:Rat)+1) ((y:Rat)+1) =
      max ((x:Rat)+s) ((y:Rat)+t) ∧
    (1-s)*(30-min (x:Rat) y) + (s-t)*(30-min ((x:Rat)+1) y) +
        t*(30-min ((x:Rat)+1) ((y:Rat)+1)) =
      30-min ((x:Rat)+s) ((y:Rat)+t) := by
  by_cases h : y ≤ x
  · have e := Rat.natCast_le_natCast.mpr h
    have h₁ := largeX x y s t h q
    rw [h₁.1,h₁.2]
    simp only [Rat.max_def,Rat.min_def]
    grind
  · have e := Rat.natCast_le_natCast.mpr (show x+1 ≤ y by omega)
    rw [Rat.natCast_add,Rat.natCast_ofNat] at e
    simp only [Rat.max_def,Rat.min_def]
    grind

theorem lower_half (x y : Nat) (s t : Rat) (p : 0 ≤ s) (q : s ≤ t) (r : t ≤ 1) :
    (1-t)*max (x:Rat) y + (t-s)*max (x:Rat) ((y:Rat)+1) +
        s*max ((x:Rat)+1) ((y:Rat)+1) =
      max ((x:Rat)+s) ((y:Rat)+t) ∧
    (1-t)*(30-min (x:Rat) y) + (t-s)*(30-min (x:Rat) ((y:Rat)+1)) +
        s*(30-min ((x:Rat)+1) ((y:Rat)+1)) =
      30-min ((x:Rat)+s) ((y:Rat)+t) := by
  have a := upper_half y x t s p q r
  have mx : ∀ x y : Rat, max x y = max y x := by intros; grind
  have mn : ∀ x y : Rat, min x y = min y x := by intros; grind
  rw [mx (x:Rat) y,mx (x:Rat) ((y:Rat)+1),mx ((x:Rat)+1) ((y:Rat)+1),
      mx ((x:Rat)+s),mn (x:Rat) y,mn (x:Rat) ((y:Rat)+1),
      mn ((x:Rat)+1) ((y:Rat)+1),mn ((x:Rat)+s)]
  exact a

set_option maxHeartbeats 1200000 in
theorem interpolate (j x y : Nat) (hj : j < 3) (hx : x < 30) (hy : y < 30)
    (s t : Rat) (sp : 0 ≤ s) (sq : s ≤ 1) (tp : 0 ≤ t) (tq : t ≤ 1) :
    30*(tax j:Rat) ≤
      max ((x:Rat)+s) ((y:Rat)+t) * linear (E j) x s +
      (30-min ((x:Rat)+s) ((y:Rat)+t)) * linear (L j) y t := by
  have ht := all_cells hj hx hy
  have x' : x+1 ≤ 30 := hx
  have y' : y+1 ≤ 30 := hy
  have x₁ := Nat.le_of_lt hx
  have y₁ := Nat.le_of_lt hy
  unfold cellOK at ht
  obtain ⟨e,f⟩ := Bool.and_eq_true _ _ |>.mp ht
  by_cases z : t ≤ s
  · have b := inside (a:=1-s) (b:=s-t) (c:=t) e (by grind) (by grind) tp (by grind)
    rw [point_spec _ _ _ x₁ y₁,point_spec _ _ _ x' y₁,point_spec _ _ _ x' y'] at b
    obtain ⟨h₁,h₂⟩ := upper_half x y s t tp z sq
    simp only [pairPrice,interp,Rat.natCast_add,Rat.natCast_ofNat] at b
    rw [h₁,h₂] at b
    unfold linear
    grind
  · have b := inside (a:=1-t) (b:=t-s) (c:=s) f (by grind) (by grind) sp (by grind)
    rw [point_spec _ _ _ x₁ y₁,point_spec _ _ _ x₁ y',point_spec _ _ _ x' y'] at b
    obtain ⟨h₁,h₂⟩ := lower_half x y s t sp (by grind) tq
    simp only [pairPrice,interp,Rat.natCast_add,Rat.natCast_ofNat] at b
    rw [h₁,h₂] at b
    unfold linear
    grind

structure Location where
  idx : Nat
  off : Rat
  lt : idx < 30
  nn : 0 ≤ off
  hi : off ≤ 1

def Location.value (x : Location) := ((x.idx:Rat)+x.off)/30
def Location.early (x : Location) (j : Nat) : Rat := -linear (E j) x.idx x.off / 10000000000
def Location.late (x : Location) (j : Nat) : Rat := -linear (L j) x.idx x.off / 10000000000
def taxAt (j : Nat) : Rat := -(tax j:Rat) / 10000000000
theorem location (s : Rat) (p : 0 ≤ s) (q : s ≤ 1) :
    ∃ x : Location, x.value=s := by
  let z := 30*s
  have b : 0 ≤ z.floor := Rat.le_floor_iff.mpr (by unfold z;rw [Rat.intCast_zero];grind)
  have a := Rat.floor_le z
  have e := Rat.lt_floor_add_one z
  rw [Rat.intCast_add,Rat.intCast_one] at e
  by_cases top : s=1
  · exact ⟨⟨29,1,by decide,by grind,by grind⟩,by rw [top]; decide +kernel⟩
  · have k : z.floor < 30 := Rat.floor_lt_iff.mpr (by unfold z;rw [Rat.intCast_ofNat];grind)
    have d : ((z.floor.toNat:Nat):Rat)=(z.floor:Rat) := by
      rw [← Rat.intCast_natCast,Int.toNat_of_nonneg b]
    refine ⟨⟨z.floor.toNat,z-(z.floor:Rat),by omega,by grind,by grind⟩,?_⟩
    change (((z.floor.toNat:Nat):Rat)+(z-(z.floor:Rat)))/30=s
    rw [d];unfold z;grind

theorem linear_nn (f : Nat → Nat) (x : Location) : 0 ≤ linear f x.idx x.off := by
  have a := Rat.mul_nonneg (show 0 ≤ 1-x.off by have := x.hi;grind)
    (Rat.natCast_nonneg (a:=f x.idx))
  have b := Rat.mul_nonneg x.nn (Rat.natCast_nonneg (a:=f (x.idx+1)))
  exact Rat.add_nonneg a b

theorem charge_column (j : Nat) (hj : j < 3) (x y : Location) :
    x.early j ≤ 0 ∧ y.late j ≤ 0 ∧ taxAt j ≤ 0 ∧
    max x.value y.value * x.early j + (1-min x.value y.value)*y.late j ≤ taxAt j := by
  have a := linear_nn (E j) x
  have b := linear_nn (L j) y
  have c := Rat.natCast_nonneg (a:=tax j)
  have l := interpolate j x.idx y.idx hj x.lt y.lt x.off y.off x.nn x.hi y.nn y.hi
  unfold Location.early Location.late Location.value taxAt
  have mx (u v : Rat) : max (u/30) (v/30) = max u v / 30 := by grind
  have mn (u v : Rat) : min (u/30) (v/30) = min u v / 30 := by grind
  rw [mx,mn]
  grind

end Offline2087.Price
