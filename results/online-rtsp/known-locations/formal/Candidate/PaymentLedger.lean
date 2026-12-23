import Candidate.ExitBits
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {r : V → Rat} {time : Rat} {plan : List V × List V} {W F D : Rat}

variable {δ e0 target a mu base0 totalTime elapsed : Rat} {r' : V → Rat}
variable {T : Episode V}

variable {H M t : Rat} {flag : Bool} {v : Tour V}


abbrev Payment (V : Type) := Tour V × Rat × Rat

def follow (d : Space V) (pool : List V) (o : V) (left : List V) (retain : Bool)
    (q a B H : Rat) (r : V → Rat) (time : Rat) : Payment V :=
  let W := quote d pool o left r time
  if retain then
    ((perform d o time (q*B) (stay d pool o left q B r time),[]),saving q B W,0)
  else
    let g := run d pool o left q a B r time
    (g,q*B-reportCost B W q a g.2,keepCredit H (q*B) (min W B) g.2)

structure Recorded (d : Space V) (pool vs : List V) (o : V) (left : List V)
    (r : V → Rat) (time B H q a M t : Rat) (retain : Bool) (p : Payment V) : Prop where
  real : Closed d o left r time p.1.1
  next : Standing pool vs p.1.1.2.2 o
  spent : time+q*B ≤ p.1.1.1
  read : OnDates d pool o left r time 0 p.1.1.1 p.1.2
  credit : 0 ≤ p.2.2
  retained : retain=true →
    let W := quote d pool o left r time
    p.2.1=saving q B W ∧ p.2.2=0 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ q*B ∧ p.2.1 ≤ B ∧
    p.1.1.1-(time+q*B)+gap (via d o o p.1.1.2.2) (B-p.2.1) ≤ gap (via d o o left) B+4*Geo.diameter d vs
  leftCost : retain=false →
    p.1.1.1-(time+q*B)+via d o o p.1.1.2.2 ≤
      B-p.2.1+132*Geo.diameter d vs+3*gap (via d o o left) B
  incentive : retain=false → ∀ flag : Bool,
    let W := quote d pool o left r time
    q*B-B*chargeLine q a t (min W B/B)+shareBefore M a flag*(H+min W B-q*B) ≤ p.2.1+M*p.2.2
  future : retain=false → p.1.1.2.2≠[] →
    ∃ x ∈ left, time<r x ∧ ∀ c ∈ p.1.2, c.2.1<r x
  nextH : retain=false →
    p.2.2=keepCredit H (q*B) (min (quote d pool o left r time) B) p.1.2

theorem stay_record (h : Standing pool vs left o) (d : Space V) (k : OfferOK B q a M t)
    (r : V → Rat) (time H : Rat) :
    Recorded d pool vs o left r time B H q a M t true (follow d pool o left true q a B H r time) := by
  have p := h.waitOrWork d k.before k.maxQ (Rat.le_of_lt k.base) r time
  have c := play d o (q*B) p.legal
  have w := (h.measured d r time).1
  obtain ⟨x,y,z⟩ := saving_bounds k.before k.maxQ (Rat.le_of_lt k.base) w
  simp only [follow,ite_true]
  refine ⟨c,c.next h,?_,by simp [OnDates],Rat.le_refl,?_,by intro;contradiction,by intro;contradiction,
    by intro;contradiction,by intro;contradiction⟩
  · dsimp only [perform,gap];grind
  · intro _
    refine ⟨rfl,rfl,x,y,Rat.le_trans y z,?_⟩
    dsimp only [perform]
    rw [show ∀ a b c : Rat, a+b+c-(a+b)=c from by intros;grind,Rat.add_comm]
    exact p.next

theorem exit_record (h : Standing pool vs left o) (d : Space V) (k : OfferOK B q a M t)
    (r : V → Rat) (time H : Rat) :
    Recorded d pool vs o left r time B H q a M t false (follow d pool o left false q a B H r time) := by
  have p := honor h d k r time
  simp only [follow,Bool.false_eq_true,ite_false]
  refine ⟨p.executed,p.executed.next h,p.duration,p.actual,(top_credit ..).1,?_,?_,?_,?_,fun _ => rfl⟩
  · intro f;contradiction
  · intro _
    have eq := p.bound;dsimp only;grind
  · intro _ f
    have := p.claim H f;dsimp only;grind
  · exact fun _ => no_delay h d k r time

theorem payment (h : Standing pool vs left o) (d : Space V) (k : OfferOK B q a M t)
    (r : V → Rat) (time H : Rat) (retain : Bool) :
    Recorded d pool vs o left r time B H q a M t retain (follow d pool o left retain q a B H r time) := by
  cases retain
  · exact exit_record h d k _ _ _
  · exact stay_record h d k _ _ _

end OnlineRTSP.Refill
