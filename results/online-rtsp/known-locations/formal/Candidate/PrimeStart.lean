import Candidate.HeadReceipt
import Candidate.PublicTail
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}
variable {job : Listing.Station Y0} {g0 : Enclose.Book} {l : List (Listing.Station Y0)}
    {parts : Y0 → List Y0} {x0 home : Y0} {tr : Listing.Trip Y0}

def allowed (l : List (Listing.Station Y0)) (b : Rat) :=
  0≤b ∧ b≤7/25*sizeOfList l

omit [DecidableEq Y0] in
theorem compatible
    (initial : Admissible pool parts l)
    (fund : allowed l b) : Listing.Feasible l b 0 := by
  have := initial.total
  exact ⟨fund.1,by have := fund.2;grind,Rat.le_refl⟩

omit [DecidableEq Y0] in
theorem allowed.skip (a : allowed (job::l) b) (zero : job.2.2.1=0) : allowed l b := by
  simpa only [allowed,size_cons,zero,Rat.zero_add] using a

omit [DecidableEq Y0] in
theorem allowed.relative (a : allowed (job::l) b) (pos : 0<sizeOfList (job::l)) :
    b/sizeOfList (job::l)≤7/25 := by
  apply Rat.le_of_mul_le_mul_right _ pos;rw [Rat.div_mul_cancel (Rat.ne_of_gt pos)]
  exact a.2

theorem first_advance (f : Enclose.ClosedBook g0) (strict : ∀ x y, d0.d x y=0 → x=y)
    (initial : Admissible pool parts (job::l)) (fund : allowed (job::l) b)
    (positive : 0<job.2.2.1) (π : Y0 → Rat) (time : Rat) :
    Met d0 pool (parts job.1) π job time (sizeOfList (job::l)) b
      (advanced g0 d0 pool π job time (sizeOfList (job::l)) b) := by
  have qualified := initial.here (compatible initial fund)
  have pos : 0<sizeOfList (job::l) := by have := qualified.left;grind
  exact checked_head f strict qualified positive (fund.relative pos) π time

theorem head_same (f : Enclose.ClosedBook g0) (strict : ∀ x y, d0.d x y=0 → x=y)
    (st : Qualified pool vs job R b 0) (live : 0<job.2.2.1) (cap : b/R≤7/25)
    (same : Drive.See π σ now) (time : Rat) :
    Matches now (advanced g0 d0 pool π job time R b)
      (advanced g0 d0 pool σ job time R b) := by
  have z := st.current live d0 π time
  have p := z.context
  dsimp only [advanced]
  split
  · exact st.same f strict _ _ same
  rename_i h
  split
  · exact st.same f strict _ _ same
  rename_i v
  have u : Region (b/R) (job.2.2.1/R) := ⟨p.slack,by grind,by grind,cap⟩
  have act := active u p.pos
  have k : 193≤0+193 := by decide
  exact known_area (decided_leader act st.jobs k d0 π time).visit
    (decided_leader act st.jobs k d0 σ time).visit same
    (head_known act st.jobs k d0 time same) (head_known act st.jobs k d0 time same.reverse) _

def premium (l : List (Listing.Station Y0)) (b : Rat) :=
  demand (sizeOfList l) b (lead l)

def boosted (g : Enclose.Book) (d : Space Y0) (pool : List Y0) (π : Y0 → Rat)
    (o : Y0) (b : Rat) : List (Listing.Station Y0) → Y0 → Rat → Listing.Trip Y0
  | [],x,t => goHome d x o t
  | a::l,x,t =>
    let time := t+d.d x a.1
    let R := sizeOfList (a::l)
    if 0<a.2.2.1 then
      let u := advanced g d pool π a time R b
      connect a.1 t u (walk g d pool π o l a.1 u.1.1 u.2.1 u.2.2.1 u.2.2.2.1)
    else
      let u := handle g d pool π a false time R b 0
      connect a.1 t u (boosted g d pool π o b l a.1 u.1.1)

theorem starts (f : Enclose.ClosedBook g0) (strict : ∀ x y, d0.d x y=0 → x=y)
    (initial : Admissible pool parts l) (fund : allowed l b)
    (π : Y0 → Rat) (o x : Y0) (time : Rat) :
    PaidTrip d0 pool parts π o l x time false b 0
      (boosted g0 d0 pool π o b l x time) (premium l b) := by
  induction l generalizing x time with
  | nil =>
    have b0 : b=0 := by
      obtain ⟨lo,hi⟩ := fund;change b≤7/25*0 at hi;grind
    have e : premium ([] : List (Listing.Station Y0)) b=nextBill false 0 0 0 0 := by
      change demand 0 b 0=_
      rw [b0,demand,Rat.zero_mul,first_charge,Listing.amount,ite_eq_left rfl]
    rw [e,b0,boosted]
    exact .nil ..
  | cons a l ih =>
    rw [boosted]
    split
    · rename_i v
      have u := first_advance f strict initial fund v π (time+d0.d x a.1)
      have pay := u.pays (lead l)
      rw [remove_size] at pay
      have tail := execution f strict initial.tail u.remaining π o a.1
        (advanced g0 d0 pool π a (time+d0.d x a.1) (sizeOfList (a::l)) b).1.1
        (advanced g0 d0 pool π a (time+d0.d x a.1) (sizeOfList (a::l)) b).2.1
      refine .step u tail ?_
      rw [premium,lead,topBasis,ite_eq_left v]
      exact pay
    · rename_i v
      have e : a.2.2.1=0 := by have := (initial a (.head _)).2;grind
      have st := initial.here (compatible initial fund)
      have u := st.zero e g0 d0 π (time+d0.d x a.1) false
      let k := handle g0 d0 pool π a false (time+d0.d x a.1) (sizeOfList (a::l)) b 0
      refine PaidTrip.step u (next:=premium l b) ?_ ?_
      · change PaidTrip _ _ _ _ _ _ _ k.1.1 k.2.1 k.2.2.1 k.2.2.2.1 _ _
        have w : k.2=(false,b,(0:Rat),(0:Rat),([]:Listing.Journal)) := by
          unfold k;rw [handle,bare,ite_eq_right v];rfl
        rw [w];exact ih initial.tail (fund.skip e) a.1 k.1.1
      · have q : premium (a::l) b=premium l b := by
          simp only [premium,lead,topBasis,ite_eq_right (show ¬(0:Rat)<0 by decide),size_cons,e,Rat.zero_add]
        rw [q]
        have j : earned k=0 := by unfold k;rw [handle,bare,ite_eq_right v];rfl
        change _≤earned k+_;rw [j,Rat.zero_add];exact Rat.le_refl

end OnlineRTSP.HeadRule

