import Candidate.PricesCombine
namespace OnlineRTSP.Bernstein

/-- Nominal basis functions are the unnormalised Bernstein products of degree
k separately in both coordinates. The code base has 384 bits per coefficient. -/
def place : Int := 2^384

structure Term where
  i : Nat
  j : Nat
  c : Int
  deriving DecidableEq, Repr

structure Pack where
  code : Int
  size : Int
  deriving DecidableEq, Repr

def Term.key (t : Term) := t.i+5*t.j
def Term.scale (t : Term) (n : Nat) := t.c*place^(t.key-n)
def Term.valid (t : Term) (k : Nat) := t.i≤k ∧ t.j≤k
def size (t : Term) : Int := t.c.natAbs
def weight (k : Nat) (x y : Rat) (t : Term) :=
  x^t.i*(1-x)^(k-t.i)*y^t.j*(1-y)^(k-t.j)
def amount (k : Nat) (x y : Rat) (t : Term) := (t.c:Rat)*weight k x y t

def whole (l : List Term) (f : Term → Int) := l.foldr (fun t a => f t+a) 0
def shifted (l : List Term) (n : Nat) := whole l (fun t => t.scale n)

def InRange (k : Nat) (l : List Term) := ∀ t∈l, t.valid k
def Expansion (x y : Rat) (k : Nat) (f : Pack) (v : Rat) :=
  ∃ l, InRange k l ∧ shifted l 0=f.code ∧ whole l size≤f.size ∧ sumOn l (amount k x y)=v

variable {x y u v p q a b c : Rat} {m n i j k : Nat} {r s t : Term}
variable {l z : List Term} {f g : Pack} {e : Int}

theorem combine (l z : List Term) (f : Term → Int) :
    whole (l++z) f=whole l f+whole z f := by
  induction l with
  | nil => exact (Int.zero_add _).symm
  | cons t l ih =>
    change f t+whole (l++z) f=f t+whole l f+_
    rw [ih,Int.add_assoc]

theorem size_nonneg (l : List Term) : 0≤whole l size := by
  induction l with
  | nil => exact Int.le_refl _
  | cons t l ih => exact Int.add_nonneg (Int.natCast_nonneg _) ih

theorem weight_nonnegative (x0 : 0≤x) (x1 : x≤1) (y0 : 0≤y) (y1 : y≤1)
    (k : Nat) (t : Term) : 0≤weight k x y t :=
  Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (Rat.pow_nonneg x0)
    (Rat.pow_nonneg (by grind))) (Rat.pow_nonneg y0)) (Rat.pow_nonneg (by grind))

theorem power_add (x : Rat) (m n : Nat) : x^(m+n)=x^m*x^n := by
  induction n with
  | zero => rw [Nat.add_zero,Rat.pow_zero,Rat.mul_one]
  | succ k ih => rw [Nat.add_succ,Rat.pow_succ,ih,Rat.pow_succ,Rat.mul_assoc]

theorem Expansion.change (h : Expansion x y k f p) (e : p=q) : Expansion x y k f q := e ▸ h

def val (n : Int) : Pack := ⟨n,n.natAbs⟩
def Pack.plus (f g : Pack) : Pack := ⟨f.code+g.code,f.size+g.size⟩
def Pack.rev (f : Pack) : Pack := ⟨-f.code,f.size⟩
def Pack.minus (f g : Pack) : Pack := f.plus g.rev
def Pack.prod (f g : Pack) : Pack := ⟨f.code*g.code,f.size*g.size⟩
def Pack.square (f : Pack) := f.prod f
def Pack.mul (f : Pack) (n : Int) := (val n).prod f

theorem basic (x y : Rat) (e : Int) : Expansion x y 0 (val e) (e:Rat) := by
  refine ⟨[⟨0,0,e⟩],?_,?_,?_,?_⟩
  · simp [InRange,Term.valid]
  · change e*place^0+0=e;rw [Int.pow_zero,Int.mul_one,Int.add_zero]
  · change ((e.natAbs:Int)+0)≤(e.natAbs:Int);omega
  · simp only [sumOn,List.foldr_cons,List.foldr_nil,amount,weight,Nat.sub_zero,Rat.pow_zero,
      Rat.mul_one,Rat.add_zero]

theorem Expansion.add (h : Expansion x y k f p) (a : Expansion x y k g q) :
    Expansion x y k (f.plus g) (p+q) := by
  obtain ⟨l,w,e,r,u⟩ := h
  obtain ⟨z,h,d,v,j⟩ := a
  refine ⟨l++z,fun _ b => (List.mem_append.mp b).elim (w _) (h _),?_,?_,?_⟩
  · unfold shifted at *;rw [combine,e,d];rfl
  · rw [combine];exact Int.add_le_add r v
  · rw [sum_append,u,j]

def opposite (t : Term) : Term := ⟨t.i,t.j,-t.c⟩

theorem invert (l : List Term) (x y : Rat) (k : Nat) :
    shifted (l.map opposite) 0= -shifted l 0 ∧ whole (l.map opposite) size=whole l size ∧
    sumOn (l.map opposite) (amount k x y)= -sumOn l (amount k x y) := by
  induction l with
  | nil => simp [shifted,whole,sumOn]
  | cons t l ih =>
    obtain ⟨a,b,c⟩ := ih
    change (opposite t).scale 0+shifted (l.map opposite) 0= -(t.scale 0+shifted l 0) ∧
        size (opposite t)+whole (l.map opposite) size=size t+whole l size ∧
        amount k x y (opposite t)+sumOn (l.map opposite) (amount k x y)=
          -(amount k x y t+sumOn l (amount k x y))
    rw [a,b,c]
    simp only [Term.scale,Term.key,opposite,size,amount,weight,Int.natAbs_neg,Rat.intCast_neg]
    grind

theorem Expansion.neg (h : Expansion x y k f p) : Expansion x y k f.rev (-p) := by
  obtain ⟨l,d,c,s,m⟩ := h
  obtain ⟨a,b,e⟩ := invert l x y k
  refine ⟨l.map opposite,?_,?_,?_,?_⟩
  · intro t r
    obtain ⟨u,v,rfl⟩ := List.mem_map.mp r
    exact d u v
  · rw [a,c];rfl
  · rw [b];exact s
  · rw [e,m]

theorem Expansion.sub (h : Expansion x y k f p) (a : Expansion x y k g q) :
    Expansion x y k (f.minus g) (p-q) := (h.add a.neg).change (by grind)

end OnlineRTSP.Bernstein

