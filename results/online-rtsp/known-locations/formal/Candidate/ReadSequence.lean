import Candidate.SinglePiece
namespace OnlineRTSP.Refill
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {pool live anchors left early late : List V}
    {x y z o : V} {g h : Graph V} {e : Edge V} {q R B : Rat}
    {pending : V → Bool}

variable {kind : Bool} {vs base route : List V}

variable {r : V → Rat} {time : Rat} {plan : List V × List V} {W F D : Rat}

variable {δ e0 target a mu base0 totalTime elapsed : Rat} {r' : V → Rat}
variable {T : Episode V}


abbrev Check := Rat × Rat × Rat
abbrev Tour (V : Type) := Episode V × List Check

def OnDates (d : Space V) (pool : List V) (o : V) (initial : List V) (r : V → Rat)
    (start offset endAt : Rat) (l : List Check) :=
  ∀ c ∈ l, offset ≤ c.1 ∧ start+(c.1-offset) ≤ c.2.1 ∧ c.2.1 ≤ endAt ∧
    c.2.2=quote d pool o initial r c.2.1

def nextSize (B q : Rat) (n : Nat) := (1-q)^n * B

def pastPrice (q : Rat) (l : List Check) := sumOn l (fun c => 2*q*c.2.2)
def sections (l : List Check) (time : Rat) :=
  sumOn l (fun c => c.1+c.2.2-time)

def sequence (d : Space V) (pool : List V) (o : V) (q : Rat) (r : V → Rat) :
    Nat → List V → Rat → Rat → Rat → Tour V
  | 0,left,t,_,_ => ((t,[],left),[])
  | k+1,left,t,B,offset =>
    let a := round d pool o left q B r t
    let g := sequence d pool o q r k a.2.2 a.1 ((1-q)*B) (offset+q*B)
    ((g.1.1,a.2.1++g.1.2.1,g.1.2.2),(offset,t,quote d pool o left r t)::g.2)

theorem next_zero (B q : Rat) : nextSize B q 0=B := by rw [nextSize,Rat.pow_zero,Rat.one_mul]
theorem next_succ (B q : Rat) (n : Nat) :
    nextSize B q (n+1)=nextSize ((1-q)*B) q n := by
  rw [nextSize,nextSize,Rat.pow_succ,Rat.mul_assoc]

theorem Closed.unseen (c : Closed d o left r time T) (later0 : T.1 ≤ elapsed) :
    inspect pool o left r elapsed=inspect pool o T.2.2 r elapsed := by
  unfold inspect Geo.notReady
  apply List.filter_congr
  intro x _
  have s : x ∈ T.2.2 → x ∈ left := fun w => c.2.subset (List.mem_append_right _ w)
  have p : x ∈ left → elapsed < r x → x ∈ T.2.2 := by
    intro m k
    rcases List.mem_append.mp (c.2.symm.subset m) with z|z
    · have := c.1.released z;grind
    · exact z
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq];grind

theorem Closed.observed (c : Closed d o left r time T) (later0 : T.1 ≤ elapsed) :
    quote d pool o left r elapsed=quote d pool o T.2.2 r elapsed := by
  unfold quote;rw [c.unseen later0]

theorem Closed.prepend {offset next endAt : Rat} {l : List Check}
    (c : Closed d o left r time T) (w : time+(next-offset) ≤ T.1) (le : offset ≤ next)
    (future : OnDates d pool o T.2.2 r T.1 next endAt l) :
    OnDates d pool o left r time offset endAt l := by
  intro x m
  obtain ⟨u,a,v,z⟩ := future x m
  exact ⟨Rat.le_trans le u,by grind,v,z.trans (c.observed (by grind)).symm⟩

end OnlineRTSP.Refill
