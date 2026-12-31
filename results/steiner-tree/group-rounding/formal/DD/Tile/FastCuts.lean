import DD.Tile.Mix
/-! Clearing denominators before kernel reduction keeps the intersection
test small. All tests are over signed integers, including on the boundary. -/
namespace DD.Tile

structure Coefs where
  a : ℤ
  b : ℤ
  c : ℤ

def units (f : Line) : ℕ := f.a.den*f.b.den*f.c.den
def liftLine (f : Line) : Coefs :=
  ⟨f.a.num*f.b.den*f.c.den, f.b.num*f.a.den*f.c.den, f.c.num*f.a.den*f.b.den⟩

def crossing (f g : Line) : Coefs :=
  let s := liftLine f
  let t := liftLine g
  ⟨s.a*t.b-s.b*t.a, s.b*t.c-t.b*s.c, t.a*s.c-s.a*t.c⟩

def which (D R P : ℤ) (v : Node) : Bool :=
    (D*v.1.num == R*v.1.den) && (D*v.2.num == P*v.2.den)

def quick (l u : ℚ) (V : List Node) (w : Coefs) : Bool :=
  let D := w.a
  let R := w.b
  let P := w.c
  (D == 0) || decide (R*D < 0) || decide ((D-R)*D < 0) ||
    decide ((P*l.den-D*l.num)*D < 0) || decide ((D*u.num-P*u.den)*D < 0) ||
    V.any (which D R P)

def fast (L : List Line) (V : List Node) (l u : ℚ) : Bool :=
  L.all fun f => L.all fun g => quick l u V (crossing f g)

theorem clear_num (r : ℚ) : (r.num:ℚ) = r*r.den :=
  (div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den:ℚ) ≠ 0)).mp r.num_div_den

theorem lift_correct (f : Line) : ((liftLine f).a : ℚ) = f.a*units f ∧
    ((liftLine f).b : ℚ) = f.b*units f ∧ ((liftLine f).c : ℚ) = f.c*units f := by
  simp only [liftLine,units,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,clear_num]
  constructor
  · ring
  constructor <;> ring

theorem cross_correct (f g : Line) (nz : f.det g ≠ 0) :
    (crossing f g).a ≠ 0 ∧
    ((crossing f g).a:ℚ)*(f.meet g).1 = (crossing f g).b ∧
    ((crossing f g).a:ℚ)*(f.meet g).2 = (crossing f g).c := by
  obtain ⟨a,b,c⟩ := lift_correct f
  obtain ⟨d,e,j⟩ := lift_correct g
  have x : ((crossing f g).a:ℚ) = f.det g * units f * units g := by
    unfold crossing Line.det;dsimp only; rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,a,b,d,e];ring
  have pos (k : Line) : (units k:ℚ) ≠ 0 := by
    exact_mod_cast (Nat.mul_ne_zero (Nat.mul_ne_zero k.a.den_ne_zero k.b.den_ne_zero) k.c.den_ne_zero)
  refine ⟨by exact_mod_cast (x.symm ▸ (mul_ne_zero (mul_ne_zero nz (pos f)) (pos g)) :
      ((crossing f g).a:ℚ) ≠ 0),?_,?_⟩
  · rw [x];dsimp only [Line.meet,crossing]
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,b,e,c,j]
    field_simp
  · rw [x];dsimp only [Line.meet,crossing]
    rw [Int.cast_sub,Int.cast_mul,Int.cast_mul,a,d,c,j]
    field_simp

theorem quick_valid {l u : ℚ} {V : List Node} {D R P : ℤ} {v : Node}
    (ok : quick l u V ⟨D,R,P⟩) (dn : D ≠ 0)
    (r : D*v.1 = (R:ℚ)) (p : D*v.2 = (P:ℚ))
    (a : 0 ≤ v.1) (b : v.1 ≤ 1) (c : l ≤ v.2) (e : v.2 ≤ u) : v ∈ V := by
  have nz : (D:ℚ) ≠ 0 := by exact_mod_cast dn
  have h1 : 0 ≤ R*D := by
    suffices (0:ℚ) ≤ R*D by exact_mod_cast this
    rw [←r];nlinarith [mul_nonneg (sq_nonneg (D:ℚ)) a]
  have h2 : 0 ≤ (D-R)*D := by
    suffices (0:ℚ) ≤ (D-R)*(D:ℚ) by exact_mod_cast this
    rw [←r];nlinarith [mul_nonneg (sq_nonneg (D:ℚ)) (sub_nonneg.mpr b)]
  have h3 : 0 ≤ (P*l.den-D*l.num)*D := by
    suffices (0:ℚ) ≤ ((P:ℚ)*l.den-(D:ℚ)*l.num)*D by exact_mod_cast this
    rw [←p,clear_num]
    have k := mul_nonneg (mul_nonneg (sq_nonneg (D:ℚ)) (sub_nonneg.mpr c))
      (Nat.cast_nonneg (α:=ℚ) l.den)
    linarith
  have h4 : 0 ≤ (D*u.num-P*u.den)*D := by
    suffices (0:ℚ) ≤ ((D:ℚ)*u.num-(P:ℚ)*u.den)*D by exact_mod_cast this
    rw [←p,clear_num]
    have k := mul_nonneg (mul_nonneg (sq_nonneg (D:ℚ)) (sub_nonneg.mpr e))
      (Nat.cast_nonneg (α:=ℚ) u.den)
    linarith
  simp only [quick,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,dn,not_lt.mpr h1,
    not_lt.mpr h2,not_lt.mpr h3,not_lt.mpr h4,false_or,List.any_eq_true,
    which,Bool.and_eq_true] at ok
  obtain ⟨w,hw,h,k⟩ := ok
  have same (t : ℚ) (s : ℤ) (eq : D*t.num = s*t.den) : (D:ℚ)*t = s := by
    have uq : (D:ℚ)*t.num = (s:ℚ)*t.den := by exact_mod_cast eq
    rw [clear_num,←mul_assoc] at uq
    exact mul_right_cancel₀ (by exact_mod_cast t.den_ne_zero : (t.den:ℚ) ≠ 0) uq
  have eq : v = w := Prod.ext (mul_left_cancel₀ nz (r.trans (same _ _ h).symm))
    (mul_left_cancel₀ nz (p.trans (same _ _ k).symm))
  exact eq.symm ▸ hw

theorem fast_valid {L : List Line} {V : List Node} {l u : ℚ} (h : fast L V l u) :
    vertices L V l u := by
  apply List.all_eq_true.mpr
  intro f hf
  apply List.all_eq_true.mpr
  intro g hg
  have z := List.all_eq_true.mp (List.all_eq_true.mp h f hf) g hg
  simp only [decide_eq_true_eq]
  by_cases d : f.det g = 0
  · exact Or.inl d
  obtain ⟨nz,r,p⟩ := cross_correct _ _ d
  by_contra! miss
  obtain ⟨_,a,b,c,e,k⟩ := miss
  exact k (quick_valid z nz r p a b c e)
end DD.Tile
