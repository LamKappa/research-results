import Candidate.Offline2087.TransferSign

/-! Linear descriptions need only be carried at the ordinary sample and
its comparison endpoint. The coefficient support also certifies which
ties involve a previously unused physical edge. -/
namespace Offline2087.Growth
variable {E : Type}
namespace Test
variable {T : Test E} {α β : Rat} {S H : List E} {m k n : Nat} {x x' y y' : Rat}

def Twin (T : Test E) (α β : Rat) (S : List E) (n m : Nat) (x x' : Rat) :=
  ∃ r : Line E, r.Short m ∧ r.Uses S ∧ ((2^n:Nat):Rat)*x=r.eval T.l T.c α ∧
    ((2^n:Nat):Rat)*x'=r.eval T.l T.c β

theorem of_rep {f : Curve} (r : Rep T.l T.c S n m f) : T.Twin α β S n m (f α) (f β) := by
  obtain ⟨v,b,u,e⟩ := r
  exact ⟨v,b,u,e _,e _⟩

namespace Twin

theorem from_int (T : Test E) (α β : Rat) (S : List E) (v : Nat) :
    T.Twin α β S 0 v (α*v) (β*v) :=
  of_rep (Rep.slope S _ _ v)
theorem zero (T : Test E) (α β : Rat) (S : List E) (n m : Nat) :
    T.Twin α β S n m 0 0 := of_rep (Rep.zero ..)

theorem widen (t : T.Twin α β S n m x x') (u : S ⊆ H) (h : m≤k) :
    T.Twin α β H n k x x' := by
  obtain ⟨v,b,q,e,f⟩ := t;exact ⟨_,b.le h,q.le u,e,f⟩

theorem relax (t : T.Twin α β S n m x x') (h : m≤k) :
    T.Twin α β S n k x x' := t.widen (fun _ a => a) h

theorem add (a : T.Twin α β S n m x x') (b : T.Twin α β S n k y y') :
    T.Twin α β S n (m+k) (x+y) (x'+y') := by
  obtain ⟨u,p,q,e,f⟩ := a
  obtain ⟨v,g,d,s,t⟩ := b
  exact ⟨_,p.add g,q.add d,by rw [Rat.mul_add,e,s,Line.add_eval],
    by rw [Rat.mul_add,f,t,Line.add_eval]⟩

theorem mul (a : T.Twin α β S n m x x') (z : Int) :
    T.Twin α β S n (z.natAbs*m) (z*x) (z*x') := by
  obtain ⟨u,p,q,e,f⟩ := a
  refine ⟨_,p.mul z,q.mul z,?_,?_⟩
  · rw [Line.mul_eval,←e];grind
  · rw [Line.mul_eval,←f];grind

theorem sub (a : T.Twin α β S n m x x') (b : T.Twin α β S n k y y') :
    T.Twin α β S n (m+k) (x-y) (x'-y') := by
  have u := a.add (b.mul (-1))
  rw [show Int.natAbs (-1)=1 by rfl,Nat.one_mul,Rat.intCast_neg,Rat.intCast_one,
    show x+(-1)*y=x-y by grind,show x'+(-1)*y'=x'-y' by grind] at u
  exact u

theorem next (a : T.Twin α β S n m x x') :
    T.Twin α β S (n+1) (2*m) x x' := by
  obtain ⟨u,p,q,e,f⟩ := a
  refine ⟨_,p.mul 2,q.mul 2,?_,?_⟩
  · rw [Line.mul_eval,←e,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat,Rat.intCast_ofNat];grind
  · rw [Line.mul_eval,←f,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat,Rat.intCast_ofNat];grind

theorem half (a : T.Twin α β S n m x x') :
    T.Twin α β S (n+1) m (x/2) (x'/2) := by
  obtain ⟨u,p,q,e,f⟩ := a
  refine ⟨_,p,q,?_,?_⟩
  · rw [←e,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat];grind
  · rw [←f,Nat.pow_succ,Rat.natCast_mul,Rat.natCast_ofNat];grind

theorem mulCount (a : T.Twin α β S n m x x') (h : y=0 ∨ y=1 ∨ y=2) :
    T.Twin α β S n (2*m) (x*y) (x'*y) := by
  rcases h with rfl|rfl|rfl
  · rw [Rat.mul_zero,Rat.mul_zero];exact zero ..
  · rw [Rat.mul_one,Rat.mul_one];exact a.relax (by omega)
  · have t := a.mul 2
    rw [Rat.intCast_ofNat,Rat.mul_comm 2 x,Rat.mul_comm 2 x'] at t
    exact t

theorem quotient (a : T.Twin α β S n m x x') (h : y=1 ∨ y=2) :
    T.Twin α β S (n+1) (2*m) (x/y) (x'/y) := by
  rcases h with rfl|rfl
  · rw [show x/1=x by grind,show x'/1=x' by grind];exact a.next
  · exact a.half.relax (by omega)

theorem le_zero (a : T.Twin α β S n m x x') (h : Gap T.height α β) (b : m≤T.B) (e : x≤0) :
    x' ≤ 0 := by
  obtain ⟨u,p,_,f,g⟩ := a
  have t : 0 < ((2^n:Nat):Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  have k := Rat.mul_le_mul_of_nonneg_left e (Rat.le_of_lt t)
  rw [f,Rat.mul_zero] at k
  apply Rat.le_of_mul_le_mul_left _ t
  rw [g,Rat.mul_zero]
  exact protects h (p.le b) k

theorem le (a : T.Twin α β S n m x x') (b : T.Twin α β S n k y y')
    (h : Gap T.height α β) (s : m+k ≤ T.B) (q : x≤y) : x' ≤ y' := by
  have := (a.sub b).le_zero h s (by grind)
  grind

end Twin

def Collision (T : Test E) (b : Rat) (S : List E) (e : E) :=
  ∃ f : Line E, f.Short T.B ∧ f.Uses S ∧ f.u e ≠ 0 ∧ f.eval T.l T.c b=0

theorem disjoint_conflicts {i j : E}
    (m : i ∈ T.l) (k : j ∈ T.l) (c : T.Collision β S i) (z : T.Collision β H j)
    (free : j ∉ S) : False := by
  obtain ⟨f,u,v,p,q⟩ := c;obtain ⟨g,a,_,d,w⟩ := z
  exact d (Line.no_new_edge T.ind T.size u a q w ⟨i,m,p⟩ k (v j free))

theorem fresh [DecidableEq E] (simple : T.l.Nodup) {e : E} (m₀ : e ∈ T.l)
    (unused : e ∉ S) (a : T.Twin α β S n m x (T.c e)) (size : 2^n+m ≤ T.B) :
    T.Collision β (e::S) e := by
  obtain ⟨v,b,h,_,f⟩ := a
  let p := (Line.unit e n).plus (v.scale (-1))
  have u : (Line.unit e n).Uses (e::S) := by
    intro j k;have d : j ≠ e := by intro q;subst j;exact k (.head _)
    simp [Line.unit,d]
  have w : v.Uses (e::S) := h.le (fun _ q => .tail _ q)
  refine ⟨p,((Line.unit_small e n).add (b.mul (-1))).le (by simpa using size),
    u.add (w.mul (-1)),?_,?_⟩
  · simp [p,Line.plus,Line.unit,Line.scale,h e unused]
    have h₀ : 0 < (2:Nat)^n := Nat.pow_pos (by decide)
    first | exact Nat.ne_of_gt h₀ | exact Int.ne_of_gt (Int.pow_pos (by decide : (0:Int)<2))
  · unfold p
    rw [Line.add_eval,Line.mul_eval,Line.unit_eval simple m₀,←f,Rat.intCast_neg,Rat.intCast_one]
    grind
end Test
end Offline2087.Growth
