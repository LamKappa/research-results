import Candidate.OnDeparture
import Candidate.SameGroup
import Candidate.PositiveBalances
import Candidate.CertRateAll
import Candidate.TimeTable
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}

def price (R X G W : Rat) := min W ((X-G)*R)/R
def sliceTime (R p X : Rat) := step p X*R
def freeTime (R p X : Rat) (k : Nat) := remaining p (step p X) k*R
def unpaidMass (R X G : Rat) := (X-G)*R

structure Phase (R p X G : Rat) (k : Nat) : Prop where
  base : 0<R
  window : Region p X
  position : k≤192
  low : 0≤G
  high : G≤spent p X k
  promise : ¬Failure p X k G

theorem Phase.bounds (h : Phase R p X G k) :
    0≤remaining p (step p X) k ∧ remaining p (step p X) k≤p ∧
    0≤freeTime R p X k ∧ freeTime R p X k≤p*R ∧ G≤X := by
  obtain ⟨b,c,e⟩ := h.window.elapsed h.position
  have n : 0≤remaining p (step p X) k := by unfold remaining;unfold spent at c;grind
  have l : remaining p (step p X) k≤p := by unfold remaining;unfold spent at b;grind
  exact ⟨n,l,Rat.mul_nonneg n (Rat.le_of_lt h.base),Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt h.base),
    Rat.le_trans h.high e⟩

theorem Phase.seen (h : Phase R p X G k) (nn : 0≤w) (need : G<goal p X)
    (none0 : choose p X k G w=none) : Rejected p X k G w ∧ k<192 := by
  have a : Rejected p X k G w := ⟨h.window,h.position,h.low,h.high,nn,need,none0⟩
  refine ⟨a,?_⟩
  by_cases e : k=192
  · subst k;exact False.elim (h.promise (.last a))
  · have := h.position;omega

theorem Rejected.slice_pos (a : Rejected p X k G w) : 0<step p X := by
  have q0 : 0<p := by
    have nn := a.small.time
    by_cases t : p=0
    · have k0 : goal p X<0 := by
        rw [t,goal,show sq 0=0 by decide +kernel,Rat.mul_zero]
        decide +kernel
      have := a.need;have := a.gain;grind
    · grind
  have := a.small.floor;unfold step;grind

theorem Rejected.progress (a : Rejected p X k G w) (k0 : k<192) :
    0≤increase (step p X) (X-G) w ∧ increase (step p X) (X-G) w≤step p X := by
  have pos := a.slice_pos;have q := (a.early k0).1
  have term := Rat.mul_nonneg (show 0≤2*step p X by grind) a.fee
  have fee : 0≤2*step p X*w/(X-G) := by
    have v : 0<X-G := by grind
    apply Rat.le_of_mul_le_mul_right _ v;rw [Rat.zero_mul,Rat.div_mul_cancel (Rat.ne_of_gt v)]
    exact term
  unfold increase;grind

theorem Phase.further (h : Phase R p X G k) (a : Rejected p X k G w) (k0 : k<192) :
    Phase R p X (next p X G w) (k+1) := by
  have j := a.progress k0
  have := h.high;have := h.low
  refine ⟨h.base,h.window,k0,?_,?_,fun r => h.promise (.more a k0 r)⟩
  · unfold next;grind
  · rw [spent_next];unfold next;grind

theorem Phase.observe (h : Phase R p X G k) (nn : 0≤W) :
    0≤price R X G W ∧ price R X G W*R=min W (unpaidMass R X G) := by
  have pos := h.base
  have := Rat.mul_nonneg (show 0≤X-G by have := h.bounds;grind) (Rat.le_of_lt pos)
  have e : price R X G W*R=min W (unpaidMass R X G) := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  refine ⟨Rat.le_of_mul_le_mul_right ?_ pos,e⟩
  rw [e,Rat.zero_mul];unfold unpaidMass;grind

theorem free_next (R p X : Rat) (k : Nat) :
    freeTime R p X k=step p X*R+freeTime R p X (k+1) := by
  unfold freeTime remaining;rw [Rat.natCast_add,Rat.natCast_ofNat];grind

end OnlineRTSP.HeadRule

