import Candidate.FactorCorners
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

variable {a b h0 : Record16} {x0 y0 : Rat} {G0 : Area} {Q : Rat} {s t : Sheet}

def screens (l : List A) (F : A→Record16) (n : Nat) (c : List Coord) :=
  c.map (fun u => grid l (fun i => stub (u (F i))) n)

def halfPanel (l : List A) (F : A→Record16) (n : Nat) : Sheet :=
  ⟨l.length,screens l F n features⟩

structure ReadyHalf (l : List A) (F : A→Record16) (n : Nat) (s : Sheet) : Prop where
  uniform : ∀ i∈l,smallEnough (F i)=true
  columns : halfPanel l F n=s

theorem certifyHalf (a : l.all (fun i => smallEnough (F i))=true) (b : halfPanel l F n=s) :
    ReadyHalf l F n s := ⟨List.all_eq_true.mp a,b⟩

def combineFields (n m : Nat) (xs ys : List Nat) :=
  List.zipWith (fun x y => x*rep m n+repeatDigit 1 n*y) xs ys
def Sheet.times (s t : Sheet) : Sheet :=
  ⟨s.size*t.size,combineFields s.size t.size s.cols t.cols⟩

theorem grid_value {u v : A→Nat} (eq : ∀ a∈l,u a=v a) (k : Nat) :
    grid l u k=grid l v k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [unpack,unpack,eq a (.head _),ih (fun _ m => eq _ (.tail _ m))]

theorem cross_one {r : Coord} (a : ∀ i∈l,smallEnough (F i)=true)
    (b : ∀ j∈w,smallEnough (G j)=true) (m : 0<l.length) (q : r∈features) :
    grid (table l w) (fun v => ticket (r (couple stitch (F v.1) (G v.2))))=
    grid l (fun i => stub (r (F i)))*rep w.length l.length+
      repeatDigit 1 l.length*grid w (fun j => stub (r (G j))) l.length := by
  rw [lift_first _ _ _ m,lift_second,←grid_add]
  apply grid_value
  rintro ⟨x,y⟩ h
  obtain ⟨p,k⟩ := occurs.mp h
  dsimp only
  rw [at_pair q]
  exact (mix_code (List.all_eq_true.mp (a x p) _ q)
    (List.all_eq_true.mp (b y k) _ q)).2

theorem cross_many (a : ∀ i∈l,smallEnough (F i)=true)
    (b : ∀ j∈w,smallEnough (G j)=true) (m : 0<l.length) (q : c⊆features) :
    columnsOf (table l w) (fun v => couple stitch (F v.1) (G v.2)) c=
    combineFields l.length w.length (screens l F 1 c) (screens w G l.length c) := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    simp only [columnsOf,combineFields,screens,List.map_cons,List.zipWith_cons_cons] at *
    rw [cross_one a b m (q (.head _)),ih (fun _ p => q (.tail _ p))]

theorem build_sheet (left : ReadyHalf l F 1 s) (right : ReadyHalf w G l.length t)
    (m : 0<l.length) :
    Sealed (table l w) (fun v => couple stitch (F v.1) (G v.2)) (s.times t) := by
  constructor
  · intro i k;have ⟨v,u⟩ := occurs.mp k
    exact safe_both (left.uniform _ v) (right.uniform _ u)
  · rw [←left.columns,←right.columns,rolls,table_length,
      cross_many left.uniform right.uniform m (List.Subset.refl _)]
    rfl

end OnlineRTSP.Deterministic.Columns

