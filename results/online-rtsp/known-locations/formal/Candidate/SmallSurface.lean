import Candidate.WideEcho
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

structure Sheet where
  size : Nat
  cols : List Nat
deriving DecidableEq

def columnsOf (l : List A) (f : A→Record16) (c : List Coord) :=
  c.map fun k => grid l (fun i => ticket (k (f i)))
def rolls (l : List A) (f : A→Record16) : Sheet :=
  ⟨l.length,columnsOf l f features⟩

def Sheet.add (l : List Nat) := l.foldr Nat.add 0

def many (n k : Nat) : List Nat→List Nat→Nat
  | h::l, b::r => h*expand n k b+many n k l r
  | _,_ => 0

def Sheet.balance (s : Sheet) := Sheet.add s.cols

theorem add_columns (l : List A) (F : A→Record16) (c : List Coord) :
    Sheet.add (columnsOf l F c)=grid l (fun i => norm (F i) c) := by
  induction c with
  | nil =>
    have v := repeated l 0
    rw [repeatDigit,Nat.zero_mul] at v
    exact v
  | cons a c ih =>
    change grid l (fun i => ticket (a (F i)))+Sheet.add (columnsOf l F c)=_
    rw [ih,←grid_add];rfl

theorem standard_size {v : Record16} {q : Coord} (hc : covered v=true) (m : q∈features) :
    ticket (q v)<radix := by
  have a : valid (q v)=true := List.all_eq_true.mp hc q m
  exact Nat.lt_of_le_of_lt (shifted a).1 (by decide +kernel)

theorem sum_size {v : Record16} (hc : covered v=true) :
    norm v<radix := by
  have a := (coordinate_size hc hc).2
  rw [show features.length=16 from rfl] at a
  exact Nat.lt_of_le_of_lt a (by decide +kernel)

theorem sparse_cross (less : w.length<l.length)
    (d : ∀ j∈w,covered (G j)=true) (h : c⊆features) :
    many w.length l.length (columnsOf l F c) (columnsOf w G c) =
      square l F w G c := by
  induction c with
  | nil => rfl
  | cons k c ih =>
    have a : ∀ j∈w,ticket (k (G j))<radix :=
      fun j m => standard_size (d _ m) (h (.head _))
    change grid l (fun i => ticket (k (F i)))*expand w.length l.length
      (grid w (fun j => ticket (k (G j))))+
        many w.length l.length (columnsOf l F c) (columnsOf w G c)=_
    rw [expand_correct less a,ih (fun _ m => h (.tail _ m))]
    rfl

theorem price_rolls (l : List A) (F : A→Record16) (u : Nat) :
    rolls (prices l u) (fun p => F p.1)=rolls l F := by
  unfold rolls columnsOf
  rw [trace_count]
  apply congrArg (Sheet.mk l.length)
  apply List.map_congr_left
  intro k _
  have q := grid_map (prices l u) (fun i => ticket (k (F i))) Prod.fst 1
  rw [trace_left] at q;exact q.symm

end OnlineRTSP.Deterministic.Columns

