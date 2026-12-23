import Candidate.LinkCost
namespace OnlineRTSP.Geo
open Network

def Grid (w : Nat) (x : Rat) := ∃ z : Int, (w:Rat)*x=(z:Rat)
variable {m k : Nat} {x y : Rat}

theorem grid_zero (m : Nat) : Grid m 0 := ⟨0,by rw [Rat.mul_zero,Rat.intCast_zero]⟩

theorem Grid.add (a : Grid m x) (b : Grid m y) : Grid m (x+y) := by
  obtain ⟨u,p⟩ := a;obtain ⟨v,q⟩ := b
  exact ⟨u+v,by rw [Rat.mul_add,p,q,Rat.intCast_add]⟩

theorem Grid.sub (a : Grid m x) (b : Grid m y) : Grid m (x-y) := by
  obtain ⟨u,p⟩ := a;obtain ⟨v,q⟩ := b
  exact ⟨u-v,by rw [Rat.intCast_sub,←p,←q];grind⟩

theorem Grid.sum {A : Type} {l : List A} {f : A → Rat}
    (h : ∀ i ∈ l, Grid m (f i)) : Grid m (sumOn l f) := by
  induction l with
  | nil => exact grid_zero m
  | cons a l ih => exact (h _ (.head _)).add (ih fun i k => h _ (.tail a k))

theorem Grid.refine (a : Grid m x) (k : Nat) : Grid (m*k) x := by
  obtain ⟨u,p⟩ := a
  exact ⟨(k:Int)*u,by rw [Nat.mul_comm,Rat.natCast_mul,Rat.mul_assoc,p,Rat.intCast_mul,
    Rat.intCast_natCast]⟩

theorem Grid.product (a : Grid m x) (b : Grid k y) : Grid (m*k) (x*y) := by
  obtain ⟨u,p⟩ := a;obtain ⟨v,q⟩ := b
  exact ⟨u*v,by rw [Rat.natCast_mul,Rat.intCast_mul,←p,←q];grind⟩

theorem Grid.size (a : Grid m x) (pos : 0 < m) (nonneg : 0 ≤ x) (cap : x ≤ y) :
    width x ≤ width y + 2*digits m := by
  obtain ⟨u,p⟩ := a
  have z := Rat.natCast_pos.mpr pos
  have ge := Rat.mul_nonneg (Rat.le_of_lt z) nonneg
  have b := Rat.mul_le_mul_of_nonneg_left cap (Rat.le_of_lt z)
  have t := Polytope.integer_width (n:=u) (x:=(m:Rat)*y)
    (by unfold Polytope.mag;grind)
  have := width_mul (m:Rat) y
  have eq : (u:Rat)/m=x := by
    have := Rat.div_mul_cancel (a:=(u:Rat)) (Rat.ne_of_gt z)
    apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right _ z <;> grind
  have h := width_div (u:Rat) m
  rw [eq,Polytope.width_nat] at h
  rw [Polytope.width_nat] at * <;> omega

theorem Grid.divide (a : Grid k x) (b : Grid m y) (pos : 0<m) (p : 0<y)
    {w : Rat} (cap : y ≤ w) :
    ∃ factor : Nat, 0 < factor ∧ digits factor ≤ digits m+width w ∧ Grid (k*factor) (x/y) := by
  obtain ⟨u,e⟩ := b
  have z := Rat.natCast_pos.mpr pos
  have q := Rat.mul_pos z p
  rw [e] at q
  have lo := Rat.intCast_pos.mp q
  have up := Rat.mul_le_mul_of_nonneg_left cap (Rat.le_of_lt z)
  have t := Polytope.integer_width (n:=u) (x:=(m:Rat)*w)
    (by unfold Polytope.mag;grind)
  have h := width_mul (m:Rat) w
  rw [Polytope.width_int] at t;rw [Polytope.width_nat] at h
  refine ⟨u.natAbs,by omega,by omega,?_⟩
  obtain ⟨v,r⟩ := a
  have eq : (u.natAbs:Rat)=(m:Rat)*y := by rw [←Rat.intCast_natCast,show (u.natAbs:Int)=u by omega,e]
  refine ⟨(m:Int)*v,?_⟩
  have u := Rat.div_mul_cancel (a:=x) (Rat.ne_of_gt p)
  rw [Rat.natCast_mul,eq,Rat.intCast_mul,Rat.intCast_natCast,←r]
  grind

variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}

structure FixedGrid (m : Nat) (d : Space V) (pool : List V) (se : List (Ball V)) (T : Rat) : Prop where
  pos : 0<m
  fees : ∀ a ∈ se, Grid m a.2
  distance : ∀ a ∈ pool, ∀ b ∈ pool, Grid m (d.d a b)
  endAt : Grid m T

structure StateGrid (k : Nat) (se : List (Ball V)) (s : Stage V) : Prop where
  pos : 0<k
  time : Grid k s.time
  rad : ∀ a ∈ se, Grid k (s.rad a)

theorem FixedGrid.price (p : FixedGrid m d pool se endTime) (s : Stage V) (a : Ball V) :
    Grid m (speed se s a) := by
  apply Grid.sum
  intro i t;split
  · exact p.fees i t
  · exact grid_zero _

omit [DecidableEq V] in
theorem width_speed_double (se : List (Ball V)) : width (2*mass se) ≤ width (mass se)+2 := by
  have z := width_mul 2 (mass se);rw [width_two] at z;omega

end OnlineRTSP.Geo
