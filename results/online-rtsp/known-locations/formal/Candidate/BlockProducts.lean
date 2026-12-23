import Candidate.IntegerBlock
namespace OnlineRTSP.Bernstein

variable {x y u v p q a b c : Rat} {m n i j k : Nat} {r s t : Term}
variable {l z : List Term} {f g : Pack} {e : Int}


def pair (s t : Term) : Term := ⟨s.i+t.i,s.j+t.j,s.c*t.c⟩

theorem pair_in (a : s.valid m) (b : t.valid n) : (pair s t).valid (m+n) :=
  ⟨Nat.add_le_add a.1 b.1,Nat.add_le_add a.2 b.2⟩

theorem pair_factors (a : s.valid m) (b : t.valid n) (x y : Rat) :
    amount (m+n) x y (pair s t)=amount m x y s * amount n x y t := by
  obtain ⟨c,d⟩ := a;obtain ⟨g,h⟩ := b
  have i : m+n-(s.i+t.i)=(m-s.i)+(n-t.i) := by omega
  have j : m+n-(s.j+t.j)=(m-s.j)+(n-t.j) := by omega
  simp only [amount,weight,pair,Rat.intCast_mul,i,j,power_add];grind

theorem pair_scale (s t : Term) :
    (pair s t).scale 0=s.scale 0*t.scale 0 := by
  have e : (pair s t).key=s.key+t.key := by dsimp only [pair,Term.key];omega
  unfold Term.scale;rw [e,Nat.sub_zero,Nat.sub_zero,Nat.sub_zero,Int.pow_add]
  dsimp only [pair];grind

theorem pair_size (s t : Term) : size (pair s t)=size s*size t := by
  simp only [size,pair,Int.natAbs_mul,Int.natCast_mul]

theorem pair_row (a : s.valid m) (b : InRange n l) (x y : Rat) :
    InRange (m+n) (l.map (pair s)) ∧
    shifted (l.map (pair s)) 0=s.scale 0*shifted l 0 ∧
    whole (l.map (pair s)) size=size s*whole l size ∧
    sumOn (l.map (pair s)) (amount (m+n) x y)=amount m x y s*sumOn l (amount n x y) := by
  refine ⟨?_,?_⟩
  · intro t h
    obtain ⟨u,v,rfl⟩ := List.mem_map.mp h
    exact pair_in a (b u v)
  induction l with
  | nil => simp [whole,shifted,sumOn]
  | cons t l ih =>
    obtain ⟨z,r,u⟩ := ih (fun t w => b t (.tail _ w))
    let j := pair s
    change (j t).scale 0+shifted (l.map j) 0=s.scale 0*(t.scale 0+shifted l 0) ∧
      size (j t)+whole (l.map j) size=size s*(size t+whole l size) ∧
      amount (m+n) x y (j t)+sumOn (l.map j) (amount (m+n) x y)=
        amount m x y s*(amount n x y t+sumOn l (amount n x y))
    unfold j
    rw [pair_scale,pair_size,pair_factors a (b t (.head _)),z,r,u]
    grind

def times (l z : List Term) := l.flatMap (fun t => z.map (pair t))

theorem sum_products (a : InRange m l) (b : InRange n z) (x y : Rat) :
    InRange (m+n) (times l z) ∧
    shifted (times l z) 0=shifted l 0*shifted z 0 ∧
    whole (times l z) size=whole l size*whole z size ∧
    sumOn (times l z) (amount (m+n) x y)=sumOn l (amount m x y)*sumOn z (amount n x y) := by
  induction l with
  | nil => simp [times,InRange,whole,shifted,sumOn]
  | cons t l ih =>
    obtain ⟨u,v,r,d⟩ := ih (fun t w => a t (.tail _ w))
    obtain ⟨p,e,k,q⟩ := pair_row (a t (.head _)) b x y
    rw [show times (t::l) z=z.map (pair t)++times l z from List.flatMap_cons]
    refine ⟨fun _ w => (List.mem_append.mp w).elim (p _) (u _),?_,?_,?_⟩
    · have join : shifted (z.map (pair t)++times l z) 0=shifted (z.map (pair t)) 0+shifted (times l z) 0 :=
        combine .. 
      rw [join,e,v]
      change _=(t.scale 0+shifted l 0)*_
      grind
    · rw [combine,k,r]
      change _=(size t+whole l size)*_
      grind
    · rw [sum_append,q,d]
      change _=(amount m x y t+sumOn l (amount m x y))*_
      grind

theorem Expansion.mul (a : Expansion x y m f p) (b : Expansion x y n g q) :
    Expansion x y (m+n) (f.prod g) (p*q) := by
  obtain ⟨l,u,v,w,r⟩ := a
  obtain ⟨z,h,k,e,c⟩ := b
  obtain ⟨i,j,t,d⟩ := sum_products u h x y
  refine ⟨times l z,i,?_,?_,?_⟩
  · rw [j,v,k];rfl
  · rw [t]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right w (size_nonneg z))
      (Int.mul_le_mul_of_nonneg_left e (Int.le_trans (size_nonneg l) w))
  · rw [d,r,c]

theorem Expansion.scale (a : Expansion x y k f p) (n : Int) :
    Expansion x y k (f.mul n) ((n:Rat)*p) := by
  have j := (basic x y n).mul a
  rw [Nat.zero_add] at j;exact j

end OnlineRTSP.Bernstein

