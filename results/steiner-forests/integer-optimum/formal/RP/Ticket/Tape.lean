import RP.Ticket.Reports
namespace Tickets
open Finset
variable {I : Type} [DecidableEq I]

/-- One overwritten coordinate is recorded after each comparison. This is
intentionally data, not a function computing the rest of the elimination. -/
def read (w : I → ℚ) : List (I × ℚ) → I → ℚ
  | [],j => w j
  | (i,q)::L,j => if j=i then q else read w L j

def tape (T : (I → ℚ) → ℚ) (w : I → ℚ) : List I → List (I × ℚ)
  | [] => []
  | i :: l =>
    let L := tape T w l
    let a := read w L
    let q := if T (toggle a i 1) ≤ T (toggle a i 0) then 1 else 0
    (i,q) :: L

theorem tape_length (T : (I → ℚ) → ℚ) (w : I → ℚ) (l : List I) :
    (tape T w l).length=l.length := by
  induction l <;> simp [tape, *]

theorem tape_equal (T : (I → ℚ) → ℚ) (w : I → ℚ) (l : List I) :
    read w (tape T w l) = finish T l w := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [finish,←ih]
    unfold choose
    split
    next h =>
      funext j
      simp only [tape,ite_eq_left h,read,toggle]
    next h =>
      funext j
      simp only [tape,ite_eq_right h,read,toggle]

variable [QCode I]
def tabulate (A : Finset I) (F : Fam I) (k d : ℕ) (f : I → ℚ) : Stage I :=
  let B := books F k d
  let w := fun _ : I => frac d
  let L := tape (total A f B) w A.serial
  ⟨live A B (read w L), fun i => (B i).image Prod.fst⟩

theorem tabulate_equal (A : Finset I) (F : Fam I) (k d : ℕ) (f : I → ℚ) :
    tabulate A F k d f = screen A F k d f := by
  simp only [tabulate,tape_equal,screen,place]

def select (A : Finset I) (f : I → ℚ) : ℕ → ℕ → Fam I → Selection I
 | 0,_,_ => ⟨A,fun _ => ∅⟩
 | k+1,d,F =>
    let z := tabulate A F (k+1) (4*d) f
    let t := select A f k (4*d) (z.cores k)
    let u := select A f k (4*d) (z.right F k)
    merge z F k t u

theorem select_equal (A : Finset I) (f : I → ℚ) (k d : ℕ) (F : Fam I) :
    select A f k d F = weighted A f k d F := by
  induction k generalizing F d with
  | zero => rfl
  | succ k ih => simp only [select,weighted,ih,tabulate_equal]

def series (A : Finset I) (F : Fam I) (k d : ℕ) : ℕ → List (Selection I)
 | 0 => []
 | t+1 =>
    let l := series A F k d t
    select A (load d l) k d F :: l

theorem series_equal (A : Finset I) (F : Fam I) (k d t : ℕ) :
    series A F k d t = stabilize A F k d t := by
  induction t <;> simp only [series,stabilize,select_equal, *]

variable {D : Type} [Fintype D]
def fast (A : Finset I) (r : I → R67.Mask D) (k d : ℕ) :=
  series A (fields A r) k (2*d) (steps A.card d)

theorem fast_equal (A : Finset I) (r : I → R67.Mask D) (k d : ℕ) :
    fast A r k d = menu A r k d := series_equal ..

end Tickets
