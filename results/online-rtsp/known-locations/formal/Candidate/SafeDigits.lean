import Candidate.CompareColumns
namespace OnlineRTSP.Deterministic.Columns
variable {q : Nat} {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}

theorem local_add (small : x<flag) (lim : y<radix) (other : z%radix<flag)
    (eq : x+radix*p+z=y+radix*q) : x≤y ∧ p+z/radix=q := by
  have first : x+z%radix<radix := by have := flag_twice;omega
  have total : x+z%radix+radix*(p+z/radix)=y+radix*q := by
    rw [Nat.mul_add];have := Nat.mod_add_div z radix;omega
  have l := congrArg (fun n => n%radix) total
  have u := congrArg (fun n => n/radix) total
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt first,
    Nat.mod_eq_of_lt lim] at l
  rw [Nat.add_mul_div_left _ _ digit_pos,Nat.add_mul_div_left _ _ digit_pos,
    Nat.div_eq_of_lt first,Nat.div_eq_of_lt lim] at u
  exact ⟨by omega,by omega⟩

theorem simultaneous (small : ∀ a∈l, f a<flag) (lim : ∀ a∈l, g a<radix)
    (eq : grid l f+z=grid l g) (mask : z &&& (grid l (fun _ => flag))=0) :
    ∀ a∈l,f a≤g a := by
  induction l generalizing z with
  | nil => simp
  | cons a l ih =>
    rw [next,next] at eq
    rw [next] at mask
    obtain ⟨u,v⟩ := borrow _ _ mask
    obtain ⟨p,q⟩ := local_add (small a (.head _)) (lim a (.head _)) u eq
    intro i m
    rcases List.mem_cons.mp m with rfl|n
    · exact p
    · exact ih (fun _ h => small _ (.tail _ h)) (fun _ h => lim _ (.tail _ h)) q v i n

theorem checked_le (small : ∀ a∈l, f a<flag) (lim : ∀ a∈l, g a<radix)
    (eq : checked l.length (grid l f) (grid l g)=true) :
    ∀ a∈l,f a≤g a := by
  obtain ⟨k,v⟩ := Bool.and_eq_true_iff.mp eq
  have w := of_decide_eq_true k
  have r := eq_of_beq v
  rw [repeated] at r
  exact simultaneous small lim (Nat.add_sub_of_le w) r

theorem join (l w : List A) (f : A→Nat) (k : Nat) :
    grid (l++w) f k=grid l f k+(radix^k)^l.length*grid w f k := by
  induction l with
  | nil => simp [grid]
  | cons a l ih =>
    rw [List.cons_append,unpack,unpack,ih,List.length_cons,Nat.pow_succ]
    grind

theorem grid_add (l : List A) (f g : A→Nat) (k : Nat) :
    grid l (fun a => f a+g a) k=grid l f k+grid l g k := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [unpack,unpack,unpack,ih];grind

theorem grid_times (l : List A) (f : A→Nat) (u k : Nat) :
    grid l (fun a => f a*u) k=grid l f k*u := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons a l ih => rw [unpack,unpack,ih];grind

theorem grid_map (l : List A) (f : B→Nat) (q : A→B) (k : Nat) :
    grid (l.map q) f k=grid l (fun a => f (q a)) k := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,unpack,unpack,ih]

def table (l : List A) (w : List B) := w.flatMap (fun j => l.map (fun i => (i,j)))

theorem table_length (l : List A) (w : List B) : (table l w).length=l.length*w.length := by
  induction w with
  | nil => simp [table]
  | cons a w ih =>
    change (l.map (fun i => (i,a)) ++ table l w).length=_
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem paired (l : List A) (w : List B) (f : A→Nat) (g : B→Nat) :
    grid (table l w) (fun p => f p.1*g p.2)=grid l f*grid w g l.length := by
  induction w with
  | nil => exact (Nat.mul_zero _).symm
  | cons a w ih =>
    let row := fun i : A => (i,a)
    change grid (l.map row ++ table l w) _=_
    rw [join,grid_map,List.length_map,Nat.pow_one,ih,unpack a]
    dsimp only [row]
    rw [grid_times];grind

end OnlineRTSP.Deterministic.Columns

