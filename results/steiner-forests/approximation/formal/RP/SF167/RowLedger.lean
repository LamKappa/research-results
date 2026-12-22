import RP.SF167.PeelOrder

/-! Materialize the list of assignments. In particular, two queries to an
already eliminated subtree do not reconstruct its dynamic program. -/
namespace R67.ForestDP

variable {V E R : Type} [DecidableEq V] [AddCommMonoid R] [LinearOrder R]
    (a : Input V E R)

@[noinline] def rowLedger : List (Leaf V E) → Unary V R → List (V × V)
  | [],f =>
    a.vertices.map fun v => (v,argmin (f v) (a.allowed v) v)
  | w::tail,f =>
    let table := tab a f w
    let z := rowLedger tail (update f w table)
    let root := lookup w.y w.y z
    let c := (lookup root (w.x,0) table).1
    (w.x,c)::z

def keyedSolve (l : List (Leaf V E)) (f : Unary V R) (x : V) :=
  lookup x x (rowLedger a l f)

theorem keyed_eq (h : Valid a) (l : List (Leaf V E)) (f : Unary V R) :
    keyedSolve a l f=solve a l f := by
  induction l generalizing f with
  | nil =>
    funext x
    exact lookup_tab _ (fun v => argmin (f v) (a.allowed v) v) _ (h.full _)
  | cons w l ih =>
    rw [solve,← ih]
    funext x
    dsimp only [keyedSolve]
    rw [rowLedger,lookup]
    rfl

theorem ledger_length (l : List (Leaf V E)) (f : Unary V R) :
    (rowLedger a l f).length = a.vertices.length + l.length := by
  induction l generalizing f with
  | nil => simp [rowLedger]
  | cons w l ih => simp [rowLedger,ih,add_assoc]

end R67.ForestDP
