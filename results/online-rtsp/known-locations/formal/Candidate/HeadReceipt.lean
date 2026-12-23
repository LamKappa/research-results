import Candidate.Transition
import Candidate.Attended
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}

variable {job : Listing.Station Y0} {g0 : Enclose.Book}

theorem at_launch (p X : Rat) : spent p X 0=0 ∧ remaining p (step p X) 0=p := by
  unfold spent remaining;rw [show ((0:Nat):Rat)=0 by decide +kernel];grind

omit [DecidableEq Y0] in
theorem edge_fee (d : Space Y0) (vs : List Y0) :
    edgeCost 0 (Geo.diameter d vs)≤floatBudget 0 (Geo.diameter d vs) := by
  apply Rat.mul_le_mul_of_nonneg_right _ (Geo.diameter_nonneg d vs)
  decide +kernel

theorem Leader.certify
    (u : Leader d0 pool vs job.1 job.2.1 π time R (b/R) (job.2.2.1/R) 0 0 out)
    (live : 0<R) (pos : 0<job.2.2.1) :
    Met d0 pool vs π job time R b (settleArea d0 job.1 π job.2.2.2 out.1,out.2) := by
  have ⟨a,c,t,w⟩ := settled_area u.visit job.2.2.2
  have initial : freeTime R (b/R) (job.2.2.1/R) 0=b := by
    rw [freeTime,(at_launch _ _).2,Rat.div_mul_cancel (Rat.ne_of_gt live)]
  have later : laterMass R (job.2.2.1/R)=R-job.2.2.1 := by
    have := Rat.div_mul_cancel (a:=job.2.2.1) (Rat.ne_of_gt live)
    unfold laterMass;grind
  have first : unpaidMass R (job.2.2.1/R) 0=job.2.2.1 := by
    have := Rat.div_mul_cancel (a:=job.2.2.1) (Rat.ne_of_gt live)
    unfold unpaidMass;grind
  have f := u.funds
  have used := u.actual
  have times := u.dated
  have acc := u.credit
  rw [initial] at f used times acc
  rw [later] at f
  refine ⟨a,f,Rat.le_trans used c,w,times.finish c,u.nonnegative,.inl acc,?_,?_⟩
  · intro v
    have m := u.promises v
    rw [later,Rat.div_mul_cancel (Rat.ne_of_gt live),Rat.mul_zero,Rat.zero_add] at m
    exact m
  · have q := u.payment
    rw [initial,first] at q
    let z := settleArea d0 job.1 π job.2.2.2 out.1
    have v := edge_fee d0 vs
    change z.1-(time+(b-out.2.2.1))+via d0 job.1 job.1 z.2.2≤
      job.2.2.1-earned out+leak d0 vs job
    have n : 0≤Listing.extra d0 job := by unfold Listing.extra Refill.gap;grind
    rw [leak,ite_eq_left pos]
    change out.1.1-(time+(b-out.2.2.1))+via d0 job.1 job.1 out.1.2.2≤
      job.2.2.1-earned out+edgeCost 0 (Geo.diameter d0 vs)+Listing.extra d0 job at q
    change z.1+via d0 job.1 job.1 z.2.2=out.1.1+via d0 job.1 job.1 out.1.2.2 at t
    grind

theorem checked_head (f : Enclose.ClosedBook g0) (strict : ∀ x y, d0.d x y=0 → x=y)
    (st : Qualified pool vs job R b 0) (c : 0<job.2.2.1) (cap : b/R≤7/25)
    (π : Y0 → Rat) (time : Rat) :
    Met d0 pool vs π job time R b (advanced g0 d0 pool π job time R b) := by
  have z := st.current c d0 π time
  have p := z.context
  rw [advanced]
  dsimp only
  split
  · rename_i h
    exact converted (st.work f strict π time false) c (ordinary z (small_start h _))
  rename_i h
  split
  · rename_i e
    have a := large_start e p.slack cap
    split at a
    · rename_i k
      rw [decide_eq_true k]
      exact converted (st.work f strict π time true) c (cut_high p.pos p.weight p.fraction a)
    · rename_i k
      rw [decide_eq_false k]
      exact converted (st.work f strict π time false) c (ordinary z a)
  · rename_i v
    have u : Region (b/R) (job.2.2.1/R) := ⟨p.slack,by grind,by grind,cap⟩
    have w := decided_leader (active u p.pos) st.jobs (fuel:=193) (by decide) d0 π time
    exact w.certify p.pos c

end OnlineRTSP.HeadRule

