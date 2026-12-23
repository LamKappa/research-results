import Candidate.IntegerBlock
namespace OnlineRTSP.Bernstein

variable {x y u v p q a b c : Rat} {m n i j k : Nat} {r s t : Term}
variable {l z : List Term} {f g : Pack} {e : Int}


def low (l : List Term) (i : Nat) := l.filter (fun t => decide (t.key=i))
def high (l : List Term) (i : Nat) := l.filter (fun t => decide (t.key≠i))

theorem size_split (l : List Term) (i : Nat) :
    whole (low l i) size+whole (high l i) size=whole l size := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    by_cases h : t.key=i
    · rw [show low (t::l) i=t::low l i by simp [low,h],
        show high (t::l) i=high l i by simp [high,h]]
      change size t+whole (low l i) size+_=size t+whole l size
      rw [Int.add_assoc,ih]
    · rw [show low (t::l) i=low l i by simp [low,h],
        show high (t::l) i=t::high l i by simp [high,h]]
      change _+(size t+whole (high l i) size)=size t+whole l size;omega

theorem value_split (l : List Term) (i : Nat) (q : Term → Rat) :
    sumOn (low l i) q+sumOn (high l i) q=sumOn l q := by
  induction l with
  | nil => exact Rat.zero_add _
  | cons t l ih =>
    by_cases h : t.key=i
    · rw [show low (t::l) i=t::low l i by simp [low,h],
        show high (t::l) i=high l i by simp [high,h]]
      change q t+sumOn (low l i) q+_=q t+sumOn l q
      rw [Rat.add_assoc,ih]
    · rw [show low (t::l) i=low l i by simp [low,h],
        show high (t::l) i=t::high l i by simp [high,h]]
      change _+(q t+sumOn (high l i) q)=q t+sumOn l q;grind

theorem abs_upper (l : List Term) :
    -whole l size ≤ whole l Term.c ∧ whole l Term.c ≤ whole l size := by
  induction l with
  | nil => exact ⟨Int.le_refl _,Int.le_refl _⟩
  | cons t l ih =>
    change -(size t+whole l size)≤t.c+whole l Term.c ∧
      t.c+whole l Term.c≤size t+whole l size
    unfold size at *;omega

theorem code_split (l : List Term) (i : Nat) (h : ∀ t∈l,i≤t.key) :
    shifted l i=whole (low l i) Term.c+place*shifted (high l i) (i+1) := by
  induction l with
  | nil => simp [shifted,whole,low,high]
  | cons t l ih =>
    have w := ih (fun a m => h _ (.tail _ m))
    have n := h t (.head _)
    by_cases b : t.key=i
    · rw [show low (t::l) i=t::low l i by simp [low,b],
        show high (t::l) i=high l i by simp [high,b]]
      change t.scale i+shifted l i=t.c+whole (low l i) Term.c+_
      rw [Term.scale,b,Nat.sub_self,Int.pow_zero,Int.mul_one,w,Int.add_assoc]
    · rw [show low (t::l) i=low l i by simp [low,b],
        show high (t::l) i=t::high l i by simp [high,b]]
      change t.scale i+shifted l i=_+place*(t.scale (i+1)+shifted (high l i) (i+1))
      have e : t.scale i=t.scale (i+1)*place := by
        unfold Term.scale;rw [show t.key-i=t.key-(i+1)+1 by omega,Int.pow_succ,Int.mul_assoc]
      rw [e,w];grind

theorem grouped (h : InRange k l) (small : k≤4) (fixed : ∀ t∈l,t.key=i) (x y : Rat) :
    sumOn l (amount k x y)=(whole l Term.c:Rat)*weight k x y ⟨i%5,i/5,0⟩ := by
  induction l with
  | nil => change 0=((0:Int):Rat)*_;rw [Rat.intCast_zero,Rat.zero_mul]
  | cons t l ih =>
    have ⟨p,_⟩ := h t (.head _)
    have e := fixed t (.head _)
    unfold Term.key at e
    have eq : weight k x y t=weight k x y ⟨i%5,i/5,0⟩ := by
      dsimp only [weight]
      rw [show i%5=t.i by omega,show i/5=t.j by omega]
    change amount k x y t+sumOn l _=((t.c+whole l Term.c:Int):Rat)*_
    rw [amount,eq,ih (fun _ b => h _ (.tail _ b)) (fun _ b => fixed _ (.tail _ b)),
      Rat.intCast_add,Rat.add_mul]


end OnlineRTSP.Bernstein

