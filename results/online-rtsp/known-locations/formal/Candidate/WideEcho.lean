import Candidate.WideMask
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
def duplicate (n k x : Nat) := x*rep n (k-1)
def filterBits (n k : Nat) := (radix-1)*rep n k
def expand (n k x : Nat) := duplicate n k x &&& filterBits n k

theorem coverBits (l : List A) (k : Nat) :
    filterBits l.length (k+1)=grid l (fun _ => radix-1) (k+1) := by
  rw [filterBits,strided l _ (by omega),Nat.mul_comm,←grid_times]
  simp only [Nat.one_mul]

theorem repeat_next (l : List A) (k : Nat) (p : 0<k) (x : Nat) (a : A) :
    duplicate (a::l).length (k+1) x=x+radix^k*duplicate l.length (k+1) x := by
  rw [duplicate,duplicate,Nat.add_sub_cancel,strided (a::l) k p,strided l k p,unpack,
    Nat.mul_add,Nat.mul_one,Nat.mul_left_comm x (radix^k)]

theorem unfold_all (s : x<radix^k) (h : ∀ a∈l,f a<radix)
    (n : j+l.length≤k) (e : x/radix^j=grid l f) :
    ((duplicate l.length (k+1) x/radix^j) &&& filterBits l.length (k+1))=grid l f (k+1) := by
  induction l generalizing j with
  | nil => rw [coverBits,show grid ([] : List A) (fun _ => radix-1) (k+1)=0 from rfl,Nat.and_zero];rfl
  | cons a l ih =>
    rw [List.length_cons] at n
    have u := h a (.head _)
    have ee : x/radix^(j+1)=grid l f := by
      rw [Nat.pow_succ,←Nat.div_div_eq_div_mul,e,next,Nat.add_mul_div_left _ _ digit_pos,
        Nat.div_eq_of_lt u,Nat.zero_add]
    have b := ih (fun i m => h _ (.tail _ m)) (by omega : j+1+l.length≤k) ee
    rw [repeat_next _ _ (by omega),coverBits,unpack,mask_low,
      echo_low (by omega : j<k),echo_high s,e,next,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt u,←coverBits,b,unpack]

theorem expand_correct (pos : l.length<k) (h : ∀ a∈l,f a<radix) :
    expand l.length k (grid l f)=grid l f k := by
  cases k with
  | zero => omega
  | succ k =>
    have u := Nat.lt_of_lt_of_le (classBound h) (Nat.pow_le_pow_right digit_pos
      (by omega : l.length≤k))
    have e := unfold_all (j:=0) u h (by omega) (by rw [Nat.pow_zero,Nat.div_one])
    rw [Nat.pow_zero,Nat.div_one] at e
    exact e

end OnlineRTSP.Deterministic.Columns

