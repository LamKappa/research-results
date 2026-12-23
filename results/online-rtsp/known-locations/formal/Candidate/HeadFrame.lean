import Candidate.FourValues
namespace OnlineRTSP.HeadRule
open Bernstein


def scale : Int := 102943948800
def coins : Int := 10000000000000
def M : Rat := (scale:Rat)
def F : Rat := (coins:Rat)

structure Level where
  pack : Pack
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def lit (q : Int) : Level := ⟨unit.mul q,q,q⟩
def Level.mul (a : Level) (q : Int) : Level := ⟨a.pack.mul q,q*a.lo,q*a.hi⟩
def Level.sub (a b : Level) : Level := ⟨a.pack.minus b.pack,a.lo-b.hi,a.hi-b.lo⟩
def Level.le (a b : Level) := decide (a.hi≤b.lo)

structure Sized (x y : Rat) (s : Level) (p : Rat) : Prop where
  exactVal : Expansion x y 1 s.pack (M*p)
  left : (s.lo:Rat) ≤ M*p
  right : M*p ≤ (s.hi:Rat)

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}

theorem scale_pos : 0<M := by decide +kernel
theorem coins_pos : 0<F := by decide +kernel

theorem Sized.of_eq (a : Sized x y A p) (h : p=q) : Sized x y A q := h ▸ a

theorem literal (x y : Rat) {z : Int} (e : M*p=(z:Rat)) : Sized x y (lit z) p := by
  refine ⟨((unit_ok x y).scale z).change ?_,?_,?_⟩
  · rw [e,Rat.mul_one]
  · rw [e];exact Rat.le_refl
  · rw [e];exact Rat.le_refl

theorem single (x y : Rat) : Sized x y (lit scale) 1 := literal x y (Rat.mul_one _)

theorem Sized.scaleBy (u : Sized x y A p) {z : Int} (nn : 0≤z) :
    Sized x y (A.mul z) ((z:Rat)*p) := by
  have t := Rat.intCast_le_intCast.mpr nn
  rw [Rat.intCast_zero] at t
  have j := Rat.mul_le_mul_of_nonneg_left u.left t
  have k := Rat.mul_le_mul_of_nonneg_left u.right t
  refine ⟨(u.exactVal.scale z).change (by grind),?_,?_⟩
  all_goals simp only [Level.mul,Rat.intCast_mul];grind

theorem Sized.multiple (u : Sized x y A p) (n : Nat) :
    Sized x y (A.mul (n:Int)) ((n:Rat)*p) := by
  have h := u.scaleBy (Int.natCast_nonneg n)
  rw [Rat.intCast_natCast] at h;exact h

theorem Sized.subtract (u : Sized x y A p) (v : Sized x y B q) :
    Sized x y (A.sub B) (p-q) := by
  have := u.left;have := v.left;have := u.right;have := v.right
  refine ⟨(u.exactVal.sub v.exactVal).change (by grind),?_,?_⟩
  all_goals simp only [Level.sub,Rat.intCast_sub];grind

theorem Sized.atMost (u : Sized x y A p) (v : Sized x y B q) (ok : A.le B=true) : p≤q := by
  have h := Rat.intCast_le_intCast.mpr (of_decide_eq_true ok)
  exact Rat.le_of_mul_le_mul_left (Rat.le_trans u.right (Rat.le_trans h v.left)) scale_pos

theorem simple_half (u : Sized x y A p) (v : Sized x y B q)
    (h : (A.mul 2).le B=true) : 2*p≤q := by
  have w := (u.scaleBy (show (0:Int)≤2 by decide)).atMost v h
  rwa [Rat.intCast_ofNat] at w

structure Box where
  p : Int
  P : Int
  l : Int
  h : Int
  deriving DecidableEq, Repr

def Box.horizontal (b : Box) := Four.mk b.p b.P b.p b.P
def Box.vertical (b : Box) := Four.mk b.l b.l b.h b.h
def Box.left (b : Box) : Level := ⟨b.horizontal.store,b.p,b.P⟩
def Box.right (b : Box) : Level := ⟨b.vertical.store,b.l,b.h⟩

structure Covers (b : Box) (p X : Rat) : Prop where
  p₀ : (b.p:Rat)≤M*p
  p₁ : M*p≤(b.P:Rat)
  x₀ : (b.l:Rat)≤M*X
  x₁ : M*X≤(b.h:Rat)

structure Inside (t : Box) (x y p X : Rat) : Prop where
  unit : UnitBox x y
  price : Sized x y t.left p
  part : Sized x y t.right X
  readP : t.horizontal.eval x y=M*p
  readX : t.vertical.eval x y=M*X

theorem Covers.localize {t : Box} (u : Covers t p X) : ∃ x y, Inside t x y p X := by
  obtain ⟨x,a,b,h⟩ := hit u.p₀ u.p₁
  obtain ⟨y,c,d,k⟩ := hit u.x₀ u.x₁
  refine ⟨x,y,⟨a,b,c,d⟩,⟨(shape x y t.horizontal).change ?_,u.p₀,u.p₁⟩,
    ⟨(shape x y t.vertical).change ?_,u.x₀,u.x₁⟩,?_,?_⟩
  · simp only [Box.horizontal,Four.eval,constant_at,h]
  · simp only [Box.vertical,Four.eval,constant_at,k]
  · simp only [Box.horizontal,Four.eval,constant_at,h]
  · simp only [Box.vertical,Four.eval,constant_at,k]

end OnlineRTSP.HeadRule

