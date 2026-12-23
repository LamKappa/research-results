import Candidate.Enclosure
namespace OnlineRTSP.Enclose
variable {p q x y u v : Rat} {s t : Jet}


def Jet.minor (s t : Jet) : Jet :=
  if s.val.hi ≤ t.val.lo then s else
  if t.val.hi ≤ s.val.lo then t else
    ⟨s.val.lowMin t.val,s.dx.hull t.dx,s.dy.hull t.dy,s.mid.lowMin t.mid⟩

theorem fitting {x y z : Rat} (lo : y ≤ z) (hi : z ≤ x) :
    ∃ a : Rat, 0 ≤ a ∧ a ≤ 1 ∧ z=a*x+(1-a)*y := by
  by_cases eq : x=y
  · exact ⟨0,Rat.le_refl,by decide +kernel,by grind⟩
  · have k : 0<x-y := by grind
    have E := Rat.div_mul_cancel (a:=z-y) (Rat.ne_of_gt k)
    refine ⟨(z-y)/(x-y),?_,?_,by grind⟩
    · apply Rat.le_of_mul_le_mul_right _ k;rw [Rat.zero_mul,E];grind
    · apply Rat.le_of_mul_le_mul_right _ k;rw [Rat.one_mul,E];grind

theorem min_split (x u y v : Rat) :
    ∃ a : Rat, 0 ≤ a ∧ a ≤ 1 ∧ min x y-min u v=a*(x-u)+(1-a)*(y-v) := by
  have t : ((y-v ≤ min x y-min u v) ∧ (min x y-min u v ≤ x-u)) ∨
      ((x-u ≤ min x y-min u v) ∧ (min x y-min u v ≤ y-v)) := by grind
  rcases t with a|a
  · exact fitting a.1 a.2
  · obtain ⟨k,n,z,r⟩ := fitting a.1 a.2
    exact ⟨1-k,by grind,by grind,by grind⟩

theorem Estimate.minor (h : Estimate p q s x u) (k : Estimate p q t y v) :
    Estimate p q (s.minor t) (min x y) (min u v) := by
  rw [Jet.minor];split
  · rename_i e
    have a := read_mono.mpr e
    have := h.here.2;have := k.here.1;have := h.across.2;have := k.across.1
    exact h.simple (by grind) (by grind)
  split
  · rename_i e
    have a := read_mono.mpr e
    have := k.here.2;have := h.here.1;have := k.across.2;have := h.across.1
    exact k.simple (by grind) (by grind)
  · obtain ⟨w,n,b,r⟩ := min_split x u y v
    obtain ⟨a,c,d,e,f⟩ := h.effect
    obtain ⟨j,l,g,y0,z⟩ := k.effect
    refine ⟨h.here.low k.here,h.across.low k.across,h.center.low k.center,
      w*a+(1-w)*j,w*c+(1-w)*l,d.across g n b,e.across y0 n b,?_⟩
    rw [r,f,z];grind

def sec (x y : Rat) :=
  if 0 ≤ x ∧ 0 ≤ y then x+y else
  if x ≤ 0 ∧ y ≤ 0 then 0 else
  if 0 < x then x*x/(x-y) else y*y/(y-x)

theorem sec_skew (x y : Rat) : sec x y=sec y x := by
  unfold sec;grind

theorem sec_identity (x y : Rat) :
    sec x y*(x-y)=Deterministic.sq (Deterministic.positive x)-
      Deterministic.sq (Deterministic.positive y) := by
  unfold sec Deterministic.sq Deterministic.positive
  split
  · grind
  split
  · grind
  split
  · rw [Rat.div_mul_cancel (show x-y≠0 by grind)];grind
  · have := Rat.div_mul_cancel (a:=y*y) (show y-x≠0 by grind)
    grind

theorem sec_cross {x y : Rat} (a : 0 < x) (b : y < 0) :
    0 ≤ sec x y ∧ sec x y ≤ x := by
  have v := sec_identity x y
  rw [show Deterministic.positive x=x by unfold Deterministic.positive;grind,
    show Deterministic.positive y=0 by unfold Deterministic.positive;grind] at v
  have w := Deterministic.sq_nn x
  have q := Rat.mul_nonneg (Rat.le_of_lt a) (show 0 ≤ -y by grind)
  have h : 0 < x-y := by grind
  unfold Deterministic.sq at *
  constructor <;> apply Rat.le_of_mul_le_mul_right _ h <;> rw [v] <;> grind

end OnlineRTSP.Enclose
