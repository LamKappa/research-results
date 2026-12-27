import Candidate.Offline2087.Redemption
import Candidate.Offline2087.Mix

namespace Offline2087.Offer.Arc
open OnlineRTSP Price Payment

/-- The occurrence-independent data. The two rows retain their own
first window and descendants. -/
structure Same (x y : Arc) : Prop where
  cost : y.cost=x.cost
  band : y.band=x.band
  child : y.X=x.X
  parent : y.Y=x.Y
  measure : y.law=x.law
  gradient : ∀ j < 3, y.diff j=x.diff j

variable {x y z : Arc}
theorem Same.refl (x : Arc) : Same x x := ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
theorem Same.trans (a : Same x y) (b : Same y z) : Same x z :=
  ⟨b.cost.trans a.cost,b.band.trans a.band,b.child.trans a.child,b.parent.trans a.parent,
    b.measure.trans a.measure,fun j h => (b.gradient j h).trans (a.gradient j h)⟩

theorem Same.base (h : Same x y) : y.gross=x.gross := by
  have phiEq (j : Nat) (q : j<3) : y.phi j=x.phi j := by
    rw [phi,phi,h.band,h.measure,h.gradient j q]
  rw [gross,gross,h.cost,shift,shift,sum3,sum3,phiEq 0 (by decide),phiEq 1 (by decide),
    phiEq 2 (by decide)]

theorem Same.reorient {u : Arc} (h : Same x y) (k : Same z u)
    (op : Opposite x z) (a : y.Valid) (b : u.Valid) : Opposite y u := by
  refine ⟨a,b,k.cost.trans (op.edge.trans h.cost.symm),k.band.trans (op.label.trans h.band.symm),
    k.child.trans (op.one.trans h.parent.symm),k.parent.trans (op.two.trans h.child.symm),
    k.measure.trans (op.law.trans h.measure.symm),?_⟩
  intro j t s
  rw [k.gradient j t,h.gradient j t,op.sign j t]

def dummy (x : Arc) : Arc := {x with first := x.band, minor := fun _ => 0}

theorem dummy_same (x : Arc) : Same x x.dummy := ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩

theorem Valid.dummy (a : x.Valid) : x.dummy.Valid := by
  refine ⟨a.nn,a.order,a.range,Nat.le_refl _,fun j _ _ => ⟨Rat.le_refl,
    (value_unit x.X j).1,fun _ => rfl⟩,a.bounded,?_,a.cap⟩
  intro j _ _
  have h : toss 0 = fun _ => 0 := by
    funext s;unfold toss;exact ite_eq_right (by have := clamp_range s;grind)
  change (x.law j).mean (toss 0)=0
  rw [h,(x.law j).const]

theorem Valid.neutral (a : x.Valid) (q : x.first=3) : x.excess=0 := by
  have h : x.band=3 := by have := a.start;have := a.range;omega
  have az (j : Nat) (m : j<3) : x.depth j=0 ∧ x.deltaAt j=0 := by
    have f : j<x.band := by omega
    have u := a.minor_ok j m f
    have r := delta_range _ (a.bounded j m) (a.mean j m f)
    have d := u.2.2 (by omega)
    rw [d,Rat.mul_zero,Rat.zero_mul] at r
    rw [depth,deltaAt,ite_eq_left f,ite_eq_left f,d]
    exact ⟨rfl,Rat.le_antisymm r.2 r.1⟩
  have fees : x.depthFee=0 ∧ x.deltaFee=0 := by
    obtain ⟨p₀,t₀⟩ := az 0 (by decide)
    obtain ⟨p₁,t₁⟩ := az 1 (by decide)
    obtain ⟨p₂,t₂⟩ := az 2 (by decide)
    rw [depthFee,deltaFee,sum3,sum3,p₀,p₁,p₂,t₀,t₁,t₂];grind
  have m : x.misses=1 := by
    rw [misses,q];simp [residual,takeFactor]
  have b : x.early=0 := by
    rw [early,h]
    simp [B,sum3,earlyPiece,Rat.add_zero]
  rw [excess,value,m,minimum,prize,gross,fees.1,fees.2,b]
  grind

def pick (x : Arc) (l : List Arc) := cheapest (fun t => -t.excess) x.dummy l

theorem pick_ok (a : x.Valid) (l : List Arc) (all : ∀ t ∈ l, Same x t ∧ t.Valid) :
    Same x (x.pick l) ∧ (x.pick l).Valid ∧ (x.band=3 → 0 ≤ (x.pick l).excess) ∧
      ∀ t ∈ l, t.excess ≤ (x.pick l).excess := by
  have m : x.pick l ∈ x.dummy::l := cheapest_mem ..
  have q : Same x (x.pick l) ∧ (x.pick l).Valid := by
    rcases List.mem_cons.mp m with e|v
    · rw [e];exact ⟨dummy_same _,a.dummy⟩
    · exact all _ v
  have h (t : Arc) (m : t ∈ x.dummy::l) : t.excess ≤ (x.pick l).excess := by
    have z := cheapest_le (fun t => -t.excess) x.dummy l m
    unfold pick;grind
  refine ⟨q.1,q.2,?_,fun t v => h t (.tail _ v)⟩
  intro e
  have t := h _ (.head _)
  rw [a.dummy.neutral e] at t
  exact t

def paidAt (x : Arc) (rear : Bool) := x.value (if rear && decide (x.first < 3) then 0 else x.misses)

/-- At a rear representative, the uncharged portion of a band-3 bill
is truly nonpositive even when the label clock has not yet been reached. -/
theorem exposed (a : x.Valid) (s : Same x y) (maximal : x.excess ≤ y.excess)
    (rear : Bool) :
    0 ≤ x.paidAt rear ∧
    x.paidAt rear ≤ y.gross + (if y.band=3 ∧ rear then 0 else y.excess) := by
  have u : 0 ≤ x.misses := (residual_unit x.X x.first).1
  let t := if rear && decide (x.first<3) then 0 else x.misses
  have p := a.value_safe (R:=t) (by unfold t;split <;> grind) (by unfold t;split <;> grind)
  change 0 ≤ x.value t ∧ x.value t ≤ _
  refine ⟨p.1,?_⟩
  have base := s.base
  split
  · next h =>
    have j : x.band=3 := s.band.symm.trans h.1
    by_cases e : x.first<3
    · have z : t=0 := by simp [t,h.2,e]
      rw [z,value,Rat.zero_mul,Rat.add_zero,base,Rat.add_zero]
      exact a.removed j
    · have l := a.neutral (by have := a.start;omega)
      unfold excess at l;grind
  · unfold excess at maximal ⊢
    grind

end Offline2087.Offer.Arc
