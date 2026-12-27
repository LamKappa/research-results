import Candidate.BoxPlanes
namespace OnlineRTSP.Polytope
variable {I : Type} [DecidableEq I] {l : List I} {B K : Nat}
    {P : List (Plane I)} {x : Vec I} {s : Rat}

theorem embeds (nd : l.Nodup) (h : shell l B P s x) (p : 0 ≤ s) (b : s ≤ 1) :
    valid (extended l) (limits l B P) (inflate x s) := by
  rw [limits,rectangular (extended_simple nd),concat_valid]
  have a := Rat.natCast_nonneg (a:=B)
  refine ⟨?_,?_,?_⟩
  · intro i m
    rw [Rat.natCast_add]
    rcases List.mem_cons.mp m with rfl|m
    · change 0 ≤ s ∧ s ≤ _;grind
    · obtain ⟨j,mem,rfl⟩ := List.mem_map.mp m
      have u := h.1 j mem
      change 0 ≤ x j ∧ x j ≤ _
      grind
  · intro r t
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp t
    rw [lifted_value,inflate_eq,axial_value nd m]
    change ((1:Int):Rat)*x i-s ≤ ((B:Int):Rat)
    have := h.1 i m
    rw [Rat.intCast_natCast];grind
  · intro r t
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp t
    rw [lifted_value,inflate_eq]
    change value l x a-s ≤ (a.limit:Rat)
    have := h.2 _ m;grind

theorem drop_lift (nd : l.Nodup) {y : Vec (Option I)}
    (h : valid (extended l) (limits l B P) y) :
    0 ≤ y none ∧ shell l B P (y none) (restrict y) := by
  rw [limits,rectangular (extended_simple nd),concat_valid] at h
  refine ⟨(h.1 _ (.head _)).1,?_,?_⟩
  · intro i m
    have c := h.1 _ (.tail _ (List.mem_map_of_mem m))
    have z := h.2.1 _ (List.mem_map_of_mem m)
    change value (extended l) y (lift (axial i 1 B)) ≤ ((B:Int):Rat) at z
    rw [lifted_value,axial_value nd m,Rat.intCast_one,Rat.intCast_natCast,Rat.one_mul] at z
    exact ⟨c.1,by grind⟩
  · intro a m
    have t := h.2.2 _ (List.mem_map_of_mem m)
    change value (extended l) y (lift a) ≤ (a.limit:Rat) at t
    rw [lifted_value] at t;grind

theorem lift_small (width : modest l K P) (p : 0 < K) (B : Nat) :
    modest (extended l) K (limits l B P) := by
  apply small_box _ p
  intro a m z h
  have q : 1 ≤ (K:Rat) := Rat.natCast_le_natCast.mpr (show 1 ≤ K from p)
  rcases List.mem_append.mp m with m|m
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    cases z with
    | none => simp only [normal,lift,mag];grind
    | some j => simp only [normal,lift,axial,mag];split <;> grind
  · obtain ⟨b,t,rfl⟩ := List.mem_map.mp m
    rcases List.mem_cons.mp h with rfl|h
    · simp only [normal,lift,mag];grind
    · obtain ⟨i,u,rfl⟩ := List.mem_map.mp h
      exact width b t i u

def separationUnit (n K : Nat) := 1/(2*(gridBound (n+1) K:Rat))

theorem separation_range (n K : Nat) :
    0 < separationUnit n K ∧ separationUnit n K ≤ 1 ∧
      gridBound (n+1) K*separationUnit n K=1/2 := by
  have p : (1:Rat) ≤ gridBound (n+1) K :=
    Rat.natCast_le_natCast.mpr (show 1 ≤ _ from Nat.pow_pos (Nat.zero_lt_succ _))
  have t : 0 < 2*(gridBound (n+1) K:Rat) := by grind
  have eq : separationUnit n K * (2*gridBound (n+1) K)=1 :=
    Rat.div_mul_cancel (Rat.ne_of_gt t)
  have x : 0 < separationUnit n K := by rw [←Rat.mul_lt_mul_right t,eq];grind
  have y := Rat.mul_le_mul_of_nonneg_right p (Rat.le_of_lt x)
  grind

theorem small_zero {u : Rat} (pu : 0 ≤ u) (n K : Nat)
    (tiny : u ≤ separationUnit n K) {d : Nat}
    (dp : 0 < d) (bound : d ≤ gridBound (n+1) K)
    {z : Int} (clear : (d:Rat)*u=(z:Rat)) : u=0 := by
  have dpos := Rat.natCast_pos.mpr dp
  have cost := px (Rat.le_of_lt dpos) (Rat.natCast_le_natCast.mpr bound) pu tiny
  rw [(separation_range n K).2.2,clear] at cost
  have hi : z<1 := Rat.intCast_lt_intCast.mp (by rw [Rat.intCast_one];grind)
  have lo : 0 ≤ z := Rat.intCast_nonneg.mp (by rw [←clear];exact Rat.mul_nonneg (Rat.le_of_lt dpos) pu)
  rw [show z=0 by omega,Rat.intCast_zero] at clear
  have u0 : u ≤ 0 := by apply Rat.le_of_mul_le_mul_left _ dpos;rw [clear,Rat.mul_zero];exact Rat.le_refl
  exact Rat.le_antisymm u0 pu

theorem approximate_exact (nd : l.Nodup) (width : modest l K P) (p : 0 < K)
    (h : shell l B P (separationUnit l.length K) x) :
    Substantial l B P := by
  have nd' := extended_simple nd
  obtain ⟨a,b,_⟩ := separation_range l.length K
  have lift := embeds nd h (Rat.le_of_lt a) b
  have cap : bounded (extended l) (limits l B P) ((B+1:Nat):Rat) := within_box nd' _ _
  obtain ⟨y,fy,iso,smaller⟩ := dominant_vertex cap lift (unit none)
  rw [unit_dot nd' (.head _),unit_dot nd' (.head _)] at smaller
  obtain ⟨pos,q⟩ := drop_lift nd fy
  obtain ⟨d,dp,m,clears⟩ := basic_denominator (lift_small width p B) iso
  obtain ⟨z,e⟩ := clears none (.head _)
  rw [extended,List.length_cons,List.length_map] at m
  have zero := small_zero pos l.length K smaller dp m e
  rw [zero] at q
  refine ⟨restrict y,?_⟩
  rw [rectangular nd]
  simpa only [shell,valid,Rat.add_zero] using q

end OnlineRTSP.Polytope
