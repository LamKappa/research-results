import Candidate.SparseDot
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

variable {a b h0 : Record16} {x0 y0 : Rat} {G0 : Area} {Q : Rat} {s t : Sheet}

theorem adjusted_rect (lt : w.length<l.length) (a : ∀ i∈w,covered (G i)=true)
    (sub : c⊆features) (F : A→Record16) :
    centeredDot w.length l.length (columnsOf l F c) (columnsOf w G c)=
      (square l F w G c:Int)+(c.length:Int)*
       ((repeatDigit 1 l.length:Int)*offset)*((offset:Int)*rep w.length l.length)-
      ((grid l (fun j => norm (F j) c):Int)*rep w.length l.length+
       (repeatDigit 1 l.length:Int)*grid w (fun j => norm (G j) c) l.length)*offset := by
  induction c with
  | nil =>
    simp only [columnsOf,List.map_nil,centeredDot,square,norm,List.foldr_nil,
      all_zero_grid,List.length_nil,Int.natCast_zero]
    grind
  | cons k c ih =>
    have z := ih (fun _ m => sub (.tail _ m))
    have d : ∀ b∈w,ticket (k (G b))<radix := fun i m => standard_size (a i m) (sub (.head _))
    have add {C : Type} (l : List C) (f : C→Record16) (stride : Nat) :
        grid l (fun i => norm (f i) (k::c)) stride=
        grid l (fun i => ticket (k (f i))) stride+grid l (fun i => norm (f i) c) stride := by
      rw [←grid_add];rfl
    rw [add,add]
    simp only [columnsOf,List.map_cons,centered_step lt,expand_correct lt d,one_repeat offset,
      Int.natCast_mul,List.length_cons]
    exact step_int (grid l (fun i => ticket (k (F i))))
      (grid w (fun j => ticket (k (G j))) l.length) (repeatDigit 1 l.length) (rep w.length l.length)
      (grid l (fun i => norm (F i) c)) (grid w (fun j => norm (G j) c) l.length)
      (square l F w G c) offset c.length _ z

def highReserve (s t : Sheet) :=
  (16:Int)*((repeatDigit 1 s.size:Int)*offset)*((offset:Int)*rep t.size s.size)
def marginInt (s t : Sheet) (u : Nat) :=
  ((u:Int)*step+highReserve s t)-
    centeredDot t.size s.size s.cols t.cols-(repeatDigit baseCost (s.size*t.size):Int)
def signed_check (n : Nat) (g : Int) :=
  decide (0≤g) && ((g.toNat &&& repeatDigit flag n)==0)

theorem difference_check (n u v : Nat) :
    signed_check n ((v:Int)-(u:Int))=checked n u v := by
  unfold signed_check checked
  by_cases h : u≤v
  · have z : ((v:Int)-(u:Int)).toNat=v-u := by omega
    rw [z,decide_eq_true h,decide_eq_true (show (0:Int)≤(v:Int)-(u:Int) by omega)]
  · rw [decide_eq_false h,decide_eq_false (show ¬(0:Int)≤(v:Int)-(u:Int) by omega)]
    rfl

end OnlineRTSP.Deterministic.Columns

