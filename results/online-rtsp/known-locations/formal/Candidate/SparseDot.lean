import Candidate.CostEntries
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

variable {a b h0 : Record16} {x0 y0 : Rat} {G0 : Area} {Q : Rat} {s t : Sheet}

def centeredDot (m n : Nat) : List Nat→List Nat→Int
  | x::l,y::w =>
    let s := repeatDigit offset n
    let h0 := if x==s || y==repeatDigit offset m then 0 else
      ((x:Int)-s)*((expand m n y:Int)-(offset*rep m n:Nat))
    h0+centeredDot m n l w
  | _,_ => 0

theorem all_zero_grid (l : List A) (k : Nat) :
    grid l (fun _ => 0) k=0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [unpack,ih,Nat.mul_zero,Nat.add_zero]

theorem expand_level (lt : m<n) (v : Nat) (size : v<radix) :
    expand m n (repeatDigit v m)=v*rep m n := by
  have l : (List.range m).length<n := by rw [List.length_range];exact lt
  have p := expand_correct (f:=fun _ => v) l (fun _ _ => size)
  rw [←repeated,List.length_range] at p
  have q := strided (List.range m) n (by omega)
  rw [List.length_range] at q
  rw [p,q,Nat.mul_comm,←grid_times];simp only [Nat.one_mul]

theorem centered_step {l w : List Nat} (lt : m<n) :
    centeredDot m n (x::l) (y::w)=
      ((x:Int)-repeatDigit offset n)*((expand m n y:Int)-(offset*rep m n:Nat))+
        centeredDot m n l w := by
  rw [centeredDot]
  split
  · rename_i e
    rcases Bool.or_eq_true_iff.mp e with j|j
    · rw [eq_of_beq j,Int.sub_self,Int.zero_mul]
    · rw [eq_of_beq j,expand_level lt _ (by decide +kernel),Int.sub_self,Int.mul_zero]
  · rfl

theorem one_repeat (a n : Nat) :
    repeatDigit a n=repeatDigit 1 n*a := by
  rw [repeatDigit,repeatDigit,Nat.one_mul,Nat.mul_comm a]

theorem step_int (a b u v y z k t m : Nat) (r : Int)
    (tail : r=((k:Int)+(m:Int)*((u:Int)*t)*((t:Int)*v)-
      (((y:Int)*v+(u:Int)*z)*t))) :
    ((a:Int)-(u:Int)*t)*((b:Int)-(t:Int)*v)+r=
      ((a*b+k:Nat):Int)+((m+1:Nat):Int)*((u:Int)*t)*((t:Int)*v)-
      (((a+y:Nat):Int)*v+(u:Int)*((b+z:Nat):Int))*t := by
  simp only [tail,Int.natCast_add,Int.natCast_mul,Int.natCast_one]
  grind

end OnlineRTSP.Deterministic.Columns

