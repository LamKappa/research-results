import Candidate.TotalReceipts
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {r : V → Rat} {time : Rat} {plan : List V × List V} {W F D : Rat}

variable {δ e0 target a mu base0 totalTime elapsed : Rat} {r' : V → Rat}
variable {T : Episode V}

variable {m : Nat}

theorem stage_sum {P z B q a W T x y t R S D E F : Rat}
    (base : z*B+(T-P*T)=q*B) (later : P*T=(1-q)*B+2*z*min W B)
    (one : x-(t+z*B)+gap R T ≤ 3*F+4*D)
    (two : y-(x+(T-P*T))+gap S (P*T) ≤ gap R T+E+4*a*D) :
    y-(t+q*B)+S ≤ B-q*B+(2*z*min W B+E)+4*(a+1)*D+3*F := by
  have k : S-P*T ≤ gap S (P*T) := by unfold gap;grind
  grind

theorem stage_pay {P z B q a W T U E : Rat}
    (base : z*B+(T-P*T)=q*B) (later : P*T=(1-q)*B+2*z*min W B)
    (one : E-U=2*(T-P*T)+a*(q*B-z*B-T)) :
    2*z*min W B+E-U=2*z*min W B+2*(q-z)*B-a*((1-q)*B+2*z*min W B) := by
  have h : q*B-z*B-T= -((1-q)*B+2*z*min W B) := by grind
  rw [h] at one;grind

theorem schedule_ok (h : Standing pool vs left o) (d : Space V) (p : 0 < B)
    (init : 0 ≤ e0) (small : e0 < 1) (start : 1-(1-e0)^m ≤ q) (lim : q ≤ 1)
    (r : V → Rat) (time : Rat) :
    Scheduled d pool vs o left r q e0 B time m (staged d pool o q e0 m B left r time) := by
  let W := quote d pool o left r time
  let P := (1-e0)^m
  let z := ratioStart P q (min W B/B)
  let T := following z B W
  let a := round d pool o left z B r time
  let g := sequence d pool o e0 r m a.2.2 a.1 T (z*B)
  have W0 := (h.measured d r time).1
  obtain ⟨p0,p1⟩ := pow_ratio init small m
  obtain ⟨nn,hi,rest,budget,ends⟩ := restore_identity p W0 p0 p1 start lim
  change z*B+(T-P*T)=q*B at budget
  change P*T=(1-q)*B+2*z*min W B at ends
  have z1 : z ≤ 1 := Rat.le_trans hi lim
  have b := Rat.le_of_lt p
  obtain ⟨v,t,_⟩ := h.block d nn z1 b r time
  have exec : Closed d o left r time a := v
  have next : MultiBound d pool vs o a.2.2 r e0 a.1 T (z*B) m g :=
    cascading (exec.next h) d init (Rat.le_of_lt small) rest r a.1 (z*B) m
  have z0 : 0 ≤ z*B := Rat.mul_nonneg nn b
  have time0 : time+z*B ≤ a.1 := t
  have final : a.1+(T-P*T) ≤ g.1.1 := next.elapsed
  change Scheduled _ _ _ _ _ _ _ _ _ _ _ ((g.1.1,a.2.1++g.1.2.1,g.1.2.2),g.2)
  refine ⟨exec.chain next.runs,?_,exec.prepend ?_ z0 next.measured,next.number,?_,?_⟩
  · change time+q*B ≤ g.1.1;grind
  · grind
  · exact stage_sum budget ends (h.first_micro d nn z1 b r time) next.debt
  · exact stage_pay budget ends (a:=2*e0*m)
      (recorded_cost d pool o r e0 (q*B) a.2.2 m a.1 T (z*B))

end OnlineRTSP.Refill
