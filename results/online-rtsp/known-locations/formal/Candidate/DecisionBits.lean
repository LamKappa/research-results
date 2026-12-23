import Candidate.ReadMass
namespace OnlineRTSP.Bit
open Stack Deterministic
variable {I A : Type} {n : I → Nat} {s : I → Expr}
    {a b c d x : I → Rat} {m : I → Point} {μ : I → Point} {val : I → Cell}

variable [Codec A]

theorem cell_fields (money : Ready n s x) (pr : Values n s m)
    (T : Tree) (D : Span) (v : Simplex) (F : Cell → A) :
    Ready n s (fun i => F (T.descend (x i) D v (m i)).1) := by
  induction T generalizing m D v with
  | leaf a => exact money.const (F ⟨a,D,v⟩)
  | time l r il ir =>
    have a := money.selectAt (money.const (middle D)) (il pr D.lower v) (ir pr D.upper v)
    exact a.same (fun i => by rw [Tree.descend];split <;> rfl)
  | edge j k l r il ir =>
    have a := (pr j).selectAt (pr k) (il (pr.changed j k) D (bisect v j k))
      (ir (pr.changed k j) D (bisect v k j))
    exact a.same (fun i => by rw [Tree.descend];split <;> rfl)

def readLeaf (x : Rat) (m : Point) (j : Index) (l : List RootBand) :=
  (startBand x l).map (fun z => z.branch.descend x z.range (roots j) (coordinates m j))

def extractField (F : Cell → A) (c : Option (Cell × Point)) := c.map (fun p => F p.1)

theorem band_bits (money : Ready n s x) (pr : Values n s m)
    (l : List RootBand) (w : Index) (F : Cell → A) :
    Ready n s (fun i => extractField F (readLeaf (x i) (m i) w l)) := by
  induction l with
  | nil => exact money.const (none : Option A)
  | cons z l ih =>
    have v := cell_fields money (pr.initial w) z.branch z.range (roots w) F
    have c := money.selectAt (money.const (scaled z.hi 1)) v.some ih
    exact c.same (fun i => by unfold extractField readLeaf;rw [startBand];split <;> rfl)

def FiniteCell (n : I → Nat) (s : I → Expr) (c : I → Cell) :=
  ∀ {A : Type} [Codec A] (F : Cell → A), Ready n s (fun i => F (c i))

theorem picked_bits (money : Ready n s x) (pr : Values n s m)
    (known : ∀ i, pickCell (x i) (m i)=some (val i,μ i)) : FiniteCell n s val := by
  intro B cb F
  have r : Ready n s (fun i => extractField F (pickCell (x i) (m i))) :=
    pr.four (fun j i => extractField F (readLeaf (x i) (m i) j (bands j)))
      (fun j => band_bits money pr (bands j) j F)
  have z : Ready n s (fun i => some (F (val i))) :=
    r.same (fun i => by rw [known i];rfl)
  have pair : Ready n s (fun i => (F (val i),())) := z
  exact pair.fst

end OnlineRTSP.Bit

