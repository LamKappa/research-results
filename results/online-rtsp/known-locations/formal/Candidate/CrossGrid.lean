import Candidate.BoundedColumns
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}

def square (l : List A) (f : A→Record16) (w : List B) (g : B→Record16) (fields : List Coord) :=
  fields.foldr (fun u sum =>
    grid l (fun i => ticket (u (f i))) * grid w (fun j => ticket (u (g j))) l.length+sum) 0

theorem add_cross (l : List A) (f : A→Record16) (w : List B) (g : B→Record16)
    (fields : List Coord) :
    square l f w g fields=grid (table l w) (fun p => dotNat (f p.1) (g p.2) fields) := by
  induction fields with
  | nil =>
    have q := repeated (table l w) 0
    rw [repeatDigit,Nat.zero_mul] at q
    exact q
  | cons u fs ih =>
    simp only [square,List.foldr_cons,dotNat] at *
    rw [grid_add,←paired,ih]


def rep (n k : Nat) := (place (n*k)-1)/(place k-1)

theorem strided (l : List A) (k : Nat) (pos : 0<k) :
    rep l.length k=grid l (fun _ => 1) k := by
  have a : 1<radix^k := Nat.one_lt_pow (by omega) (show 1<radix by decide +kernel)
  have eq : (radix^k-1)*grid l (fun _ => 1) k+1=(radix^k)^l.length := by
    induction l with
    | nil => rfl
    | cons t l ih =>
      rw [unpack,List.length_cons,Nat.pow_succ,←ih,Nat.mul_add,Nat.mul_one]
      have z : radix^k-1+1=radix^k := by omega
      rw [←Nat.mul_assoc,Nat.add_mul,Nat.one_mul];grind
  rw [rep,place_eq,place_eq,Nat.mul_comm l.length k,Nat.pow_mul,←eq,Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by omega)]

theorem lift_first (l : List A) (w : List B) (f : A→Nat) (pos : 0<l.length) :
    grid l f*rep w.length l.length=grid (table l w) (fun p => f p.1) := by
  rw [strided w _ pos,←paired];simp only [Nat.mul_one]

theorem lift_second (l : List A) (w : List B) (f : B→Nat) :
    repeatDigit 1 l.length*grid w f l.length=grid (table l w) (fun p => f p.2) := by
  rw [repeated,←paired];simp only [Nat.one_mul]

theorem occurs {i : A} {j : B} : (i,j)∈table l w ↔ i∈l ∧ j∈w := by
  simp [table];grind

end OnlineRTSP.Deterministic.Columns

