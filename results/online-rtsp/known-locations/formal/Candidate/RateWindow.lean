import Candidate.HeadFrame
namespace OnlineRTSP.HeadRule
open Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Pack} {A B : Level} {tag : Bool}
variable {t : Box}

def Box.aligned (r : Box) := decide
  (192*(r.p/192)=r.p ∧ 192*(r.P/192)=r.P ∧ 192*(r.l/192)=r.l ∧ 192*(r.h/192)=r.h)

def Box.piece (r : Box) : Box := ⟨r.p/192,r.P/192,r.l/192,r.h/192⟩
def Box.delta (r : Box) (tag : Bool) := if tag then r.piece.right else r.piece.left
def Box.rest (r : Box) (tag : Bool) (k : Nat) :=
  if tag then r.left.sub ((r.delta true).mul (k:Int)) else (r.delta false).mul (192-(k:Int))
def Box.tail (r : Box) := (lit scale).sub r.right
def step (p X : Rat) := min p X/192
def remaining (p d : Rat) (k : Nat) := p-(k:Rat)*d
def Applies (tag : Bool) (p X : Rat) := if tag then X≤p else p≤X

theorem split_four (a : Four) (x y : Rat) :
    Four.eval ⟨192*a.a,192*a.b,192*a.c,192*a.d⟩ x y=192*a.eval x y := by
  simp only [Four.eval,interpolate,Rat.intCast_mul,Rat.intCast_ofNat];grind

theorem divide_scale (a : Four) (p : Rat)
    (e : 192*a.eval x y=M*p) :
    Expansion x y 1 a.store (M*(p/192)) := by
  apply (shape x y a).change;grind

theorem Inside.split (h : Inside t x y p X) (j : t.aligned=true) :
    Inside t.piece x y (p/192) (X/192) := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true j
  have divide {z : Int} (h : 192*(z/192)=z) : ((z/192:Int):Rat)=(z:Rat)/192 := by
    have v := congrArg (fun m : Int => (m:Rat)) h
    change ((192*(z/192):Int):Rat)=(z:Rat) at v
    rw [Rat.intCast_mul,Rat.intCast_ofNat] at v;grind
  have l : (t.p:Rat) ≤ M*p := h.price.left
  have r : M*p ≤ (t.P:Rat) := h.price.right
  have s : (t.l:Rat) ≤ M*X := h.part.left
  have w : M*X ≤ (t.h:Rat) := h.part.right
  have ph : t.horizontal.eval x y=M*p := h.readP
  have vh : t.vertical.eval x y=M*X := h.readX
  refine ⟨h.unit,⟨divide_scale _ _ ?_,?_,?_⟩,⟨divide_scale _ _ ?_,?_,?_⟩,?_,?_⟩
  · change 192*t.piece.horizontal.eval x y=_
    rw [←split_four];simp only [Box.piece,Box.horizontal,a,b];exact ph
  · change ((t.p/192:Int):Rat)≤_;rw [divide a];grind
  · change _≤((t.P/192:Int):Rat);rw [divide b];grind
  · change 192*t.piece.vertical.eval x y=_
    rw [←split_four];simp only [Box.piece,Box.vertical,c,d];exact vh
  · change ((t.l/192:Int):Rat)≤_;rw [divide c];grind
  · change _≤((t.h/192:Int):Rat);rw [divide d];grind
  · have e := split_four t.piece.horizontal x y
    have f : 192*t.piece.horizontal.eval x y=M*p := by
      rw [←e];simp only [Box.piece,Box.horizontal,a,b];exact ph
    grind
  · have e := split_four t.piece.vertical x y
    have f : 192*t.piece.vertical.eval x y=M*X := by
      rw [←e];simp only [Box.piece,Box.vertical,c,d];exact vh
    grind

theorem Inside.step_size (h : Inside t x y p X) (j : t.aligned=true) (z : Applies tag p X) :
    Sized x y (t.delta tag) (step p X) := by
  have m := h.split j
  unfold Box.delta step;unfold Applies at z;split
  · exact m.part.of_eq (by grind)
  · exact m.price.of_eq (by grind)

theorem Inside.rest_size (h : Inside t x y p X) (j : t.aligned=true) (z : Applies tag p X)
    (cap : k≤192) :
    Sized x y (t.rest tag k) (remaining p (step p X) k) := by
  have u := h.step_size j z
  cases tag
  · change p≤X at z
    have z0 : min p X=p := by grind
    have e := u.scaleBy (z:=192-(k:Int)) (by omega)
    apply e.of_eq
    rw [remaining,step,z0,Rat.intCast_sub,Rat.intCast_natCast,Rat.intCast_ofNat];grind
  · exact h.price.subtract (u.multiple k)

theorem Inside.tail (h : Inside t x y p X) : Sized x y t.tail (1-X) :=
  (single ..).subtract h.part

end OnlineRTSP.HeadRule

