import Candidate.SquaredBand
namespace OnlineRTSP.Enclose

structure Jet where
  val : Band
  dx : Band
  dy : Band
  mid : Band
  deriving DecidableEq, Repr

def const (v : Band) : Jet := ⟨v,pt 0,pt 0,v⟩

def Jet.neg (s : Jet) : Jet := ⟨s.val.negate,s.dx.negate,s.dy.negate,s.mid.negate⟩
def Jet.add (s t : Jet) : Jet :=
  ⟨s.val.plus t.val,s.dx.plus t.dx,s.dy.plus t.dy,s.mid.plus t.mid⟩
def Jet.sub (s t : Jet) : Jet :=
  ⟨s.val.minus t.val,s.dx.minus t.dx,s.dy.minus t.dy,s.mid.minus t.mid⟩
def Jet.mul (s t : Jet) : Jet :=
  ⟨s.val.product t.val,(s.dx.product t.val).plus (s.val.product t.dx),
    (s.dy.product t.val).plus (s.val.product t.dy),s.mid.product t.mid⟩
def Jet.div (s t : Jet) : Jet :=
  let z := s.val.quotient t.val
  ⟨z,(s.dx.minus (z.product t.dx)).quotient t.val,
    (s.dy.minus (z.product t.dy)).quotient t.val,s.mid.quotient t.mid⟩

structure Estimate (p q : Rat) (s : Jet) (x u : Rat) : Prop where
  here : s.val.good x
  across : s.val.good u
  center : s.mid.good u
  effect : ∃ X Y, s.dx.good X ∧ s.dy.good Y ∧ x-u=X*p+Y*q

variable {p q x y u v : Rat} {s t : Jet}

theorem const_ok {b : Band} (h : b.good x) (p q : Rat) :
    Estimate p q (const b) x x :=
  ⟨h,h,h,0,0,zero_ok,zero_ok,by grind⟩

def Jet.positive (s : Jet) := s.val.pos && s.mid.pos

namespace Estimate
theorem simple (h : Estimate p q s x u) (a : x=y) (b : u=v) : Estimate p q s y v := by
  rw [←a,←b];exact h

theorem neg (h : Estimate p q s x u) : Estimate p q s.neg (-x) (-u) := by
  obtain ⟨a,b,f,g,e⟩ := h.effect
  exact ⟨h.here.inv,h.across.inv,h.center.inv,-a,-b,f.inv,g.inv,by grind⟩

theorem add (h : Estimate p q s x u) (k : Estimate p q t y v) :
    Estimate p q (s.add t) (x+y) (u+v) := by
  obtain ⟨a,b,f,g,e⟩ := h.effect
  obtain ⟨i,j,r,w,z⟩ := k.effect
  exact ⟨h.here.add k.here,h.across.add k.across,h.center.add k.center,
    a+i,b+j,f.add r,g.add w,by grind⟩

theorem sub (h : Estimate p q s x u) (k : Estimate p q t y v) :
    Estimate p q (s.sub t) (x-y) (u-v) := by
  obtain ⟨a,b,f,g,e⟩ := h.effect
  obtain ⟨i,j,r,w,z⟩ := k.effect
  exact ⟨h.here.sub k.here,h.across.sub k.across,h.center.sub k.center,
    a-i,b-j,f.sub r,g.sub w,by grind⟩

theorem mul (h : Estimate p q s x u) (k : Estimate p q t y v) :
    Estimate p q (s.mul t) (x*y) (u*v) := by
  obtain ⟨a,b,f,g,e⟩ := h.effect
  obtain ⟨i,j,r,w,z⟩ := k.effect
  refine ⟨h.here.mul k.here,h.across.mul k.across,h.center.mul k.center,
    a*y+u*i,b*y+u*j,(f.mul k.here).add (h.across.mul r),(g.mul k.here).add (h.across.mul w),?_⟩
  have := congrArg (fun m => m*y) e
  have := congrArg (fun m => u*m) z
  grind

theorem div (h : Estimate p q s x u) (k : Estimate p q t y v) (pos : t.positive=true) :
    Estimate p q (s.div t) (x/y) (u/v) := by
  rw [Jet.positive,Bool.and_eq_true] at pos
  obtain ⟨a,b,f,g,e⟩ := h.effect
  obtain ⟨i,j,r,w,z⟩ := k.effect
  have profit := h.here.div k.here pos.1
  refine ⟨profit,h.across.div k.across pos.1,h.center.div k.center pos.2,
    (a-x/y*i)/v,(b-x/y*j)/v,(f.sub (profit.mul r)).div k.across pos.1,
    (g.sub (profit.mul w)).div k.across pos.1,?_⟩
  have b0 := k.across.pos pos.1
  have eq := Rat.div_mul_cancel (a:=x) (Rat.ne_of_gt (k.here.pos pos.1))
  have q1 := congrArg (fun t => (x/y)*t) z
  let A := a-x/y*i
  let B := b-x/y*j
  have fit : A/v*p+B/v*q=(A*p+B*q)/v := by simp only [Rat.div_def];grind
  rw [fit]
  have p0 := Rat.div_mul_cancel (a:=u) (Rat.ne_of_gt b0)
  have d0 := Rat.div_mul_cancel (a:=A*p+B*q) (Rat.ne_of_gt b0)
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ b0 <;>
    rw [d0] <;> unfold A B <;> grind

end Estimate
end OnlineRTSP.Enclose
