import Candidate.SlopeJet
namespace OnlineRTSP.Enclose
open Deterministic

def Band.center (b : Band) := (b.lo+b.hi)/2
def Band.radius (b : Band) := b.hi-b.center
def Band.around (b : Band) (i j : Int) : Jet := ⟨b,pt i,pt j,pt b.center⟩

structure Tile where
  x : Band
  y : Band
  deriving DecidableEq, Repr

def Tile.P (t : Tile) := t.x.around quantum 0
def Tile.X (t : Tile) := t.y.around 0 quantum
def Tile.deltaP (t : Tile) (p : Rat) := p-read t.x.center
def Tile.deltaX (t : Tile) (X : Rat) := X-read t.y.center

def Tile.radius (t : Tile) (u : Jet) :=
  roundHi (u.dx.mag*t.x.radius) quantum+roundHi (u.dy.mag*t.y.radius) quantum

def Tile.range (t : Tile) (u : Jet) : Band :=
  let r := t.radius u
  ⟨max (u.mid.lo-r) u.val.lo,min (u.mid.hi+r) u.val.hi⟩

structure Within (t : Tile) (p X : Rat) : Prop where
  horizontal : t.x.good p
  vertical : t.y.good X

def Bounds (t : Tile) (p X : Rat) (s : Jet) (u v : Rat) :=
  Estimate (t.deltaP p) (t.deltaX X) s u v

variable {t : Tile} {p X x y u v : Rat} {s : Jet} {b : Band}

theorem Band.good.centered (h : b.good x) : b.good (read b.center) := by
  have := h.ordered
  unfold Band.good
  rw [read_mono,read_mono]
  unfold Band.center;omega

theorem Band.good.radius (h : b.good x) :
    x-read b.center ≤ read b.radius ∧ -(x-read b.center) ≤ read b.radius := by
  have a := read_mono.mpr (show b.center-b.lo ≤ b.hi-b.center by unfold Band.center;omega)
  rw [read_minus,read_minus] at a
  rw [Band.radius,read_minus]
  unfold Band.good at h;grind

theorem Within.P (h : Within t p X) : Bounds t p X t.P p (read t.x.center) :=
  ⟨h.horizontal,h.horizontal.centered,pt_ok _,1,0,one_ok,zero_ok,
    by unfold Tile.deltaP;grind⟩

theorem Within.xVal (h : Within t p X) : Bounds t p X t.X X (read t.y.center) :=
  ⟨h.vertical,h.vertical.centered,pt_ok _,0,1,zero_ok,one_ok,
    by unfold Tile.deltaX;grind⟩

theorem product_radius {x y a b : Rat} (u : x ≤ a ∧ -x ≤ a) (v : y ≤ b ∧ -y ≤ b) :
    x*y ≤ a*b ∧ -(x*y) ≤ a*b := by
  have pos : 0 ≤ a := by grind
  have k := Rat.mul_le_mul_of_nonneg_left v.1 pos
  have w := Rat.mul_le_mul_of_nonneg_left v.2 pos
  by_cases q : 0 ≤ y
  · have := Rat.mul_le_mul_of_nonneg_right u.1 q
    have := Rat.mul_le_mul_of_nonneg_right u.2 q;grind
  · have p : 0 ≤ -y := by grind
    have := Rat.mul_le_mul_of_nonneg_right u.1 p
    have := Rat.mul_le_mul_of_nonneg_right u.2 p;grind

theorem Within.bound (h : Within t p X) (a : Bounds t p X s u v) :
    (t.range s).good u := by
  obtain ⟨c,d,l,r,e⟩ := a.effect
  have x := product_radius l.absolute h.horizontal.radius
  have y := product_radius r.absolute h.vertical.radius
  have tx := upper_product s.dx.mag t.x.radius
  have ty := upper_product s.dy.mag t.y.radius
  have m := a.center;have k := a.here
  unfold Tile.deltaP Tile.deltaX at e
  simp only [Tile.range,Tile.radius,Band.good,read_max,read_min,read_minus,read_plus]
  unfold Band.good at m k
  grind

end OnlineRTSP.Enclose
