import Candidate.LeafArea
namespace OnlineRTSP.Deterministic

def alpha : Rat := 189999/1000000

/-- Observable at time T+A. The route field records the actual selected
    witnesses. The two prices old and reserve are summed over each batch. -/
structure Proposal (Route : Type) where
  route : Route
  first : Rat
  second : Rat
  old : Point
  reserve : Point

structure Launch where
  cell : Cell
  x : Rat
  y : Rat
  length : Rat
  excess : Rat
  work : Rat
  masses : Point
  remain : Point

def Launch.L (p : Launch) := 3/2 - p.work
def Launch.B (p : Launch) := basis p.cell.target
def Launch.a (p : Launch) := proportion p.cell.target
def Launch.c (p : Launch) := p.cell.wing.need p.x p.y
def Launch.k (p : Launch) := kappa p.cell.target
def Launch.dec (p : Launch) : Point := fun i => 3/2*p.masses i - p.remain i

variable {Route : Type} (p : Launch) (z : Proposal Route)

def extra := z.first+z.second-p.x
def tail := z.second+min z.first (min z.second (p.length/2))
def spare := p.x+extra p z-tail p z
def buffer (d : Rat) := d-extra p z
def free (d : Rat) := p.B+buffer p z d-p.excess
def limit (d : Rat) := 1+alpha*(1+p.x+d)+buffer p z d

/-- Exact maximum from (28), computed per entry. No term uses a future
    release time, the calendar-dependent objective, or an offline optimum. -/
def defer :=
  max 0 (max (extra p z+total z.reserve)
    (max (total z.old-p.B+extra p z+p.excess-spare p z-(p.x-p.y)/2)
      (p.c+(1-p.a)*extra p z-(p.L-p.excess)-p.k*p.excess)))

def Payable (d : Rat) :=
  0 ≤ d ∧ total z.reserve ≤ buffer p z d ∧
  total z.old ≤ free p z d+spare p z+(p.x-p.y)/2 ∧
  p.excess + max 0 (p.c-p.a*d-(1-p.a)*buffer p z d-p.k*p.excess) ≤ p.L

theorem deferral_iff (h : p.excess ≤ p.L) (d : Rat) :
    Payable p z d ↔ defer p z ≤ d := by
  unfold Payable defer free buffer
  have e : p.c-p.a*d-(1-p.a)*(d-extra p z)-p.k*p.excess =
      p.c+(1-p.a)*extra p z-p.k*p.excess-d := by grind
  rw [e]
  grind

theorem payable (h : p.excess ≤ p.L) : Payable p z (defer p z) :=
  (deferral_iff p z h _).mpr Rat.le_refl

def prefer (l r : Proposal Route) : Proposal Route :=
  if defer p l ≤ defer p r then l else r

/-- Earliest listed minimizer, not a choice indexed by the analysis. -/
def winner (p : Launch) : Proposal Route → List (Proposal Route) → Proposal Route
  | v,[] => v
  | v,w::ws => prefer p v (winner p w ws)

theorem winner_least (l : List (Proposal Route)) :
    winner p z l ∈ z::l ∧
    ∀ y ∈ z::l, defer p (winner p z l) ≤ defer p y := by
  induction l generalizing z with
  | nil => exact ⟨.head _,by intro y t;rw [List.mem_singleton.mp t];exact Rat.le_refl⟩
  | cons w ws ih =>
    obtain ⟨m,n⟩ := ih w
    rw [winner,prefer]
    split
    · refine ⟨.head _,?_⟩
      intro y h
      rcases List.mem_cons.mp h with rfl|h
      · exact Rat.le_refl
      · exact Rat.le_trans (by assumption) (n y h)
    · refine ⟨.tail _ m,?_⟩
      intro y h
      rcases List.mem_cons.mp h with rfl|h
      · grind
      · exact n y h

theorem comparison_chronology (h : p.excess ≤ p.L) (l : List (Proposal Route))
    {y : Proposal Route} (m : y ∈ z::l) {d : Rat} (q : Payable p y d) :
    let v := winner p z l
    v ∈ z::l ∧ Payable p v (defer p v) ∧ defer p v ≤ d :=
  ⟨(winner_least p z l).1,payable p _ h,
    Rat.le_trans ((winner_least p z l).2 y m) ((deferral_iff p y h d).mp q)⟩

def Launch.Legal (p : Launch) :=
  0 ≤ p.x ∧ 0 ≤ p.y ∧ p.y ≤ p.x ∧ (p.cell.wing.openY=false → p.y=0) ∧
  0 ≤ p.excess ∧ p.excess ≤ p.L ∧ 0 ≤ p.work ∧ total p.remain=p.work ∧
  total p.masses=1 ∧ (∀ i, 0 ≤ p.dec i)

def Proposal.Legal (z : Proposal Route) :=
  (∀ i, 0 ≤ z.reserve i) ∧ (∀ i, 0 ≤ z.old i) ∧ total z.old ≤ 1

theorem sum_nn {t : Point} (h : ∀ i, 0 ≤ t i) : 0 ≤ total t := by
  have a := h 0;have b := h 1;have c := h 2;have d := h 3
  unfold total;grind

theorem spare_nonneg : 0 ≤ spare p z := by
  unfold spare extra tail;grind

theorem Launch.dec_sum {p : Launch} (ok : p.Legal) : total p.dec=p.L := by
  obtain ⟨_,_,_,_,_,_,_,r,m,_⟩ := ok
  unfold dec L
  unfold total at *
  grind

theorem applied {d : Rat} (h : p.Legal) (k : z.Legal) (q : Payable p z d) :
    PreControl p.cell p.x p.y (spare p z) p.L p.excess (buffer p z d) d p.dec := by
  have s := p.dec_sum h
  obtain ⟨_,ny,by',ey,na,le,_,_,_,dec⟩ := h
  obtain ⟨nd,r,_,u⟩ := q
  have n := sum_nn k.1
  refine ⟨ny,by',ey,spare_nonneg ..,na,le,Rat.le_trans n r,nd,?_,dec,s⟩
  unfold Launch.c Launch.k Launch.a at u
  grind

end OnlineRTSP.Deterministic
