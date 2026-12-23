import Candidate.DriveList
namespace OnlineRTSP.Drive
open Network
variable {V : Type} {d : Space V} {r r' : V → Rat} {o x y z : V}
    {t u v w h : Rat} {s a b c : Script V} {l m : List V}

variable {f : Stops V} {H : List V}


abbrev Moment (V : Type) := V × Rat × Rat
abbrev ScanState (V : Type) := V × Rat × List (Moment V)
def pass (d : Space V) (f : Stops V) (r : V → Rat) (q : ScanState V) (v : V) : ScanState V :=
  let u := q.2.1+d.d q.1 v
  let z := u+(f r v u).1
  (v,z,q.2.2++[(v,q.2.1,u)])

def advance (d : Space V) (f : Stops V) (r : V → Rat) (x : V) (t : Rat)
    (l : List V) := l.foldl (pass d f r) (x,t,[])

def lineOf (f : Stops V) (r : V → Rat) (m : Moment V) :=
  go m.2.1 m.1::(f r m.1 m.2.2).2

def observations (m : Moment V) := (m.1,m.2.2)

def finishLog (d : Space V) (o : V) (f : Stops V) (r : V → Rat) (q : ScanState V) : Journal V :=
  (q.2.1+d.d q.1 o,q.2.2.flatMap (lineOf f r)++[go q.2.1 o],q.2.2.map observations)

theorem roll (d : Space V) (o : V) (f : Stops V) (r : V → Rat) (x : V) (t : Rat)
    (past : List (Moment V)) (l : List V) :
    let y := travel d o f r x t l
    finishLog d o f r (l.foldl (pass d f r) (x,t,past)) =
      (y.1,past.flatMap (lineOf f r)++y.2.1,past.map observations++y.2.2) := by
  induction l generalizing x t past with
  | nil => simp only [List.foldl_nil,finishLog,travel,List.append_nil]
  | cons v l ih =>
    rw [List.foldl_cons]
    dsimp only [pass]
    rw [ih]
    simp only [travel,List.flatMap_append,List.map_append,List.flatMap_cons,List.flatMap_nil,
      List.map_cons,List.map_nil,List.append_assoc,List.nil_append,List.cons_append,lineOf,observations]

theorem by_visits (d : Space V) (o : V) (f : Stops V) (r : V → Rat) (x : V) (t : Rat) (l : List V) :
    finishLog d o f r (advance d f r x t l)=travel d o f r x t l :=
  roll d o f r x t [] l

def Growth (d : Space V) (f : Stops V) (r : V → Rat) (b : Nat) : Prop :=
  ∀ x y t, width (t+d.d x y) ≤ width t+b ∧
     width (t+d.d x y+(f r y (t+d.d x y)).1) ≤ width t+b

def SmallState (q : ScanState V) (k : Nat) :=
  width q.2.1 ≤ k ∧ ∀ m ∈ q.2.2, width m.2.1 ≤ k ∧ width m.2.2 ≤ k

theorem incremental {k b : Nat} {q : ScanState V}
    (h : Growth d f r b) (prev : SmallState q k) (y : V) :
    SmallState (pass d f r q y) (k+b) := by
  have v := h q.1 y q.2.1
  have pre := prev.1
  dsimp only [SmallState,pass]
  refine ⟨by omega,?_⟩
  intro a m;rcases List.mem_append.mp m with p|p
  · have := prev.2 a p;omega
  · rw [List.mem_singleton.mp p];dsimp only;omega

theorem advance_small {b : Nat} (h : Growth d f r b) (x : V) (t : Rat) (l : List V) :
    let q := advance d f r x t l
    q.2.2.length=l.length ∧ SmallState q (width t+l.length*b) := by
  suffices aux : ∀ p : List V, 
      let q := advance d f r x t p.reverse
      q.2.2.length=p.reverse.length ∧ SmallState q (width t+p.reverse.length*b) by
    simpa only [List.reverse_reverse] using aux l.reverse
  intro p;induction p with
  | nil =>
    simp [advance,SmallState]
  | cons v p ih =>
    have ⟨c,s⟩ := ih
    have w := incremental h s v
    simp only [List.reverse_cons,advance,List.foldl_append,List.foldl_cons,List.foldl_nil,
      List.length_append,List.length_cons,List.length_nil,Nat.succ_mul]
    unfold advance at c w
    refine ⟨?_,?_⟩
    · simp only [pass,List.length_append,c,List.length_cons,List.length_nil]
    · rw [Nat.add_assoc] at w;exact w

end OnlineRTSP.Drive
