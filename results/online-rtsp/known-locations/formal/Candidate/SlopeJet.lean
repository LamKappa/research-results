import Candidate.SecantBounds
namespace OnlineRTSP.Enclose
open Deterministic
variable {p q x y u v : Rat} {s t : Jet}


def two : Band := pt (2*quantum)
def unitRange : Band := ⟨0,quantum⟩

def Jet.squared (s : Jet) : Jet :=
  let m := two.product s.val
  ⟨s.val.square,m.product s.dx,m.product s.dy,s.mid.square⟩

def Jet.plusSquare (s : Jet) : Jet :=
  let m := two.product s.val.up
  ⟨s.val.up.square,m.product s.dx,m.product s.dy,s.mid.up.square⟩

def Jet.secant (s t : Jet) : Jet :=
  if 0 ≤ s.val.lo ∧ 0 ≤ t.val.lo then s.add t else
  if s.val.hi ≤ 0 ∧ t.val.hi ≤ 0 then const (pt 0) else
    ⟨s.val.secant t.val,(unitRange.product s.dx).plus (unitRange.product t.dx),
     (unitRange.product s.dy).plus (unitRange.product t.dy),s.mid.secant t.mid⟩

theorem double_ok : two.good 2 := by
  have e : read (2*quantum)=2 := by decide +kernel
  exact e ▸ pt_ok _

theorem sec_at (x : Rat) : sec x x=2*Deterministic.positive x := by
  unfold sec Deterministic.positive;grind

theorem double_bounds {b : Band} (h : b.good x) (u0 : b.good u) :
    (two.product b).good (x+u) := by
  have k : b.good ((x+u)/2) := by unfold Band.good at *;grind
  have v := double_ok.mul k
  rwa [show 2*((x+u)/2)=x+u by grind] at v

theorem positive_seat {b : Band} (h : b.good x) (u0 : b.good u) :
    (two.product b.up).good (sec x u) := by
  have a := twice_mono h.1 u0.1
  have y := twice_mono h.2 u0.2
  rw [sec_at] at a y
  have k : b.up.good (sec x u/2) := by
    simp only [Band.up,Band.good,read_max,read_zero]
    unfold Deterministic.positive at *;grind
  have v := double_ok.mul k
  rwa [show 2*(sec x u/2)=sec x u by grind] at v

theorem Estimate.square (h : Estimate p q s x u) :
    Estimate p q s.squared (sq x) (sq u) := by
  obtain ⟨a,b,c,d,e⟩ := h.effect
  have m := double_bounds h.here h.across
  refine ⟨h.here.sq,h.across.sq,h.center.sq,_,_,m.mul c,m.mul d,?_⟩
  have := congrArg (fun z => (x+u)*z) e
  unfold sq;grind

theorem Estimate.hinge (h : Estimate p q s x u) :
    Estimate p q s.plusSquare (sq (Deterministic.positive x)) (sq (Deterministic.positive u)) := by
  obtain ⟨a,b,c,d,e⟩ := h.effect
  have m := positive_seat h.here h.across
  refine ⟨h.here.high.sq,h.across.high.sq,h.center.high.sq,_,_,m.mul c,m.mul d,?_⟩
  rw [←sec_identity,e];grind

theorem unit_ok {x : Rat} (lo : 0 ≤ x) (hi : x ≤ 1) : unitRange.good x := by
  simp only [unitRange,Band.good,read_zero,read_unit];exact ⟨lo,hi⟩

theorem Estimate.secant (h : Estimate p q s x u) (k : Estimate p q t y v) :
    Estimate p q (s.secant t) (sec x y) (sec u v) := by
  rw [Jet.secant];split
  · rename_i e
    have lo := sign_plus e.1;have hi := sign_plus e.2
    rw [active_sec (Rat.le_trans lo h.here.1) (Rat.le_trans hi k.here.1),
      active_sec (Rat.le_trans lo h.across.1) (Rat.le_trans hi k.across.1)]
    exact h.add k
  split
  · rename_i e
    have lo := sign_minus e.1;have hi := sign_minus e.2
    rw [inactive_sec (Rat.le_trans h.here.2 lo) (Rat.le_trans k.here.2 hi),
      inactive_sec (Rat.le_trans h.across.2 lo) (Rat.le_trans k.across.2 hi)]
    exact const_ok zero_ok .. 
  obtain ⟨a,b,c,d,e⟩ := h.effect
  obtain ⟨f,g,i,j,r⟩ := k.effect
  obtain ⟨l,n,m,w⟩ := sec_gradient x y u
  obtain ⟨t0,t1,t2,z⟩ := sec_gradient y u v
  have L := unit_ok n m;have T := unit_ok t1 t2
  refine ⟨h.here.sec k.here,h.across.sec k.across,h.center.sec k.center,_,_,
    (L.mul c).add (T.mul i),(L.mul d).add (T.mul j),?_⟩
  rw [sec_skew y u,sec_skew v u,r] at z;rw [e] at w;grind

end OnlineRTSP.Enclose
